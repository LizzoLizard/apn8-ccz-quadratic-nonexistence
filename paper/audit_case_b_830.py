"""Regenerate and compare the mixed-column three-spaces in Proposition 6.2."""

import argparse
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import re


PARITY = tuple(bin(value).count("1") % 2 for value in range(32))
COORDINATES = tuple(
    (i, j) for i, j in combinations_with_replacement(range(4), 2)
    if (i, j) != (0, 3)
)


def canonical_form(b):
    """Rows of A_(alpha,t) in the star basis, with J the reverse identity."""
    alpha, t = b & 15, b >> 4
    return (alpha << 1,) + tuple(
        ((alpha >> i) & 1) | (t << (4 - i)) for i in range(4)
    )


def apply_rows(rows, vector):
    return sum(PARITY[row & vector] << i for i, row in enumerate(rows))


def pack(rows):
    return sum(row << (5 * i) for i, row in enumerate(rows))


def lift(code):
    """The column for symmetric S with S[0,3]=0 and v=0."""
    symmetric_rows = [0] * 4
    for index, (i, j) in enumerate(COORDINATES):
        if code & (1 << index):
            symmetric_rows[i] |= 1 << j
            symmetric_rows[j] |= 1 << i
    diagonal = sum(row & (1 << i) for i, row in enumerate(symmetric_rows))
    # The lower four rows form J S, and the coefficient of t is zero.
    return (diagonal, *reversed(symmetric_rows))


def rref_three_spaces():
    """Yield one basis per three-space in the nine quotient coordinates."""
    for pivots in combinations(range(9), 3):
        row_choices = []
        for pivot in pivots:
            free = [1 << j for j in range(pivot + 1, 9) if j not in pivots]
            row_choices.append([
                (1 << pivot) | sum(bits)
                for bits in product(*((0, bit) for bit in free))
            ])
        yield from product(*row_choices)


def space_key(basis):
    a, b, c = basis
    return tuple(sorted({a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c}))


def generate(forms, lifts):
    radicals = [
        [u for u in range(1, 32) if apply_rows(form, u) == 0]
        for form in forms
    ]
    rank_four_points = {radical[0] for radical in radicals[16:] if len(radical) == 1}
    if rank_four_points != set(range(1, 32, 2)):
        raise ValueError("rank-four radicals do not exhaust the affine hyperplane")
    for b, (u,) in enumerate(radicals[16:], start=16):
        if any(PARITY[apply_rows(rows, b) & u] for rows in lifts):
            raise ValueError(f"a quotient lift fails the rank-four equation at index {b}")

    restrictions = []
    for b in range(1, 16):
        points = radicals[b]
        if len(points) != 7 or any(point & 1 for point in points):
            raise ValueError(f"unexpected rank-two radical at index {b}")
        # Each column records the nonzero radical vectors it kills.
        kill_masks = [
            sum((PARITY[apply_rows(rows, b) & u] ^ 1) << i for i, u in enumerate(points))
            for rows in lifts
        ]
        single_point = [0] * 128
        for i, u in enumerate(points):
            single_point[1 << i] = 1 << u
        restrictions.append((kill_masks, single_point))

    accepted = {}
    examined = 0
    for basis in rref_three_spaces():
        examined += 1
        a, b, c = basis
        seen = 0
        for masks, point in restrictions:
            selected = point[masks[a] & masks[b] & masks[c]]
            if selected == 0 or selected & seen:
                break
            seen |= selected
        else:
            accepted[space_key(basis)] = basis
    return examined, accepted


def shear_pivots(forms):
    """Echelon basis for the shear subspace in the packed column coordinates."""
    pivots = {}
    for i in range(5):
        columns = [apply_rows(forms[1 << j], 1 << i) for j in range(5)]
        value = pack(tuple(
            sum(((col >> row) & 1) << j for j, col in enumerate(columns))
            for row in range(5)
        ))
        for bit, vector in sorted(pivots.items(), reverse=True):
            if value & bit:
                value ^= vector
        if value == 0:
            raise ValueError("the five shear columns are dependent")
        pivots[1 << (value.bit_length() - 1)] = value
    return sorted(pivots.items(), reverse=True)


def reduce_column(value, pivots):
    for bit, vector in pivots:
        if value & bit:
            value ^= vector
    return value


def read_array(header, name, width):
    match = re.search(rf"\b{name}\s*\[\d+\]\s*\[{width}\]\s*=\s*\{{(.*?)\}};", header, re.S)
    if match is None:
        raise ValueError(f"missing {name} array")
    rows = re.findall(r"\{([^{}]*)\}", match[1])
    return [tuple(int(token.strip().rstrip("uU")) for token in row.split(",")) for row in rows]


def compare_to_release(path, forms, quotient_codes, accepted):
    header = path.read_text(encoding="utf-8")
    if read_array(header, "A1_ROWS", 5) != forms:
        raise ValueError("the released A1_ROWS differ from the canonical forms")
    pivots = shear_pivots(forms)
    coordinates = {
        reduce_column(value, pivots): code for code, value in enumerate(quotient_codes)
    }
    if len(coordinates) != 512:
        raise ValueError("the proposed lifts are not distinct modulo the shears")

    released = set()
    for index, basis in enumerate(read_array(header, "C_MATS", 3)):
        if len(basis) != 3 or any(not 0 <= value < 1 << 25 for value in basis):
            raise ValueError(f"C_MATS row {index} is not a triple of column codes")
        try:
            key = space_key(tuple(coordinates[reduce_column(value, pivots)] for value in basis))
        except KeyError as error:
            raise ValueError(f"C_MATS row {index} has a column outside E") from error
        if len(key) != 7 or 0 in key or key in released:
            raise ValueError(f"C_MATS row {index} is dependent modulo E_0 or duplicates a space")
        released.add(key)

    missing = accepted.keys() - released
    extra = released - accepted.keys()
    if missing or extra:
        raise ValueError(f"lists differ: {len(missing)} missing and {len(extra)} extra spaces")
    print(f"Exact quotient-space match: {len(released)} released entries, no missing or extra spaces")


def write_header(path, forms, quotient_codes, accepted):
    with path.open("x", encoding="utf-8") as output:
        output.write("#pragma once\n#include <stdint.h>\n")
        output.write("static const uint8_t A1_ROWS[32][5] = {\n")
        for rows in forms:
            output.write("  {" + ",".join(map(str, rows)) + "},\n")
        output.write(f"}};\nstatic const uint32_t C_MATS[{len(accepted)}][3] = {{\n")
        for basis in accepted.values():
            output.write("  {" + ", ".join(f"{quotient_codes[code]}u" for code in basis) + "},\n")
        output.write("};\n")
    print(f"Wrote canonical lifts to {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("released_header", nargs="?", type=Path, help="path to case_b_830.h")
    parser.add_argument("--write-header", type=Path, help="write new canonical lifts to this path")
    args = parser.parse_args()

    forms = [canonical_form(b) for b in range(32)]
    lifts = [lift(code) for code in range(512)]
    quotient_codes = [pack(rows) for rows in lifts]
    examined, accepted = generate(forms, lifts)
    if (examined, len(accepted)) != (788_035, 830):
        raise ValueError(f"unexpected census: {examined} tested, {len(accepted)} admissible")
    print(f"Quotient three-spaces tested: {examined:,}")
    print(f"Admissible quotient three-spaces: {len(accepted):,}")
    if args.released_header:
        compare_to_release(args.released_header, forms, quotient_codes, accepted)
    if args.write_header:
        write_header(args.write_header, forms, quotient_codes, accepted)


if __name__ == "__main__":
    main()
