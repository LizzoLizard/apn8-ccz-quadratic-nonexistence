"""Replay the normalized mixed-column census in Proposition 8.3."""

from functools import lru_cache
from itertools import permutations, product


# Table 4 lists the basis matrices as 16-bit row codes.
REPRESENTATIVE_BASES = (
    (4105, 18, 8352, 19456),
    (4105, 18, 8612, 19456),
    (4105, 18, 8928, 19456),
    (18, 12717, 4681, 19456),
)
PARITY = tuple(bin(value).count("1") % 2 for value in range(16))


def span(basis):
    vectors = {0}
    for vector in basis:
        vectors |= {previous ^ vector for previous in vectors}
    return frozenset(vectors)


def column_matrix(diagonal, off_diagonal):
    """Encode the matrix in (6) from the diagonal and off-diagonal of D."""
    a, b, c = (diagonal >> index & 1 for index in range(3))
    d, e, f = (off_diagonal >> index & 1 for index in range(3))
    rows = (
        a | (d << 1) | (e << 2) | (a << 3),
        d | (b << 1) | (f << 2) | (b << 3),
        e | (f << 1) | (c << 2) | (c << 3),
        diagonal,
    )
    return sum(row << (4 * index) for index, row in enumerate(rows))


def candidate_spaces():
    spaces = set()
    for line in range(1, 8):
        # Choose one lift of each coordinate generator modulo the kernel line.
        lifts = [value for value in range(8) if value < (value ^ line)]
        for first, second, third in product(lifts, repeat=3):
            spaces.add(span((
                column_matrix(0, line),
                column_matrix(1, first),
                column_matrix(2, second),
                column_matrix(4, third),
            )))
    return spaces


def changes_of_basis(shears):
    """Return the columns of H for each quotient action and axis shear."""
    for top in permutations(range(1, 8), 3):
        if len(span(top)) != 8:
            continue
        for shear in shears:
            rows = (*top, 8 | shear)
            yield tuple(
                sum((row >> column & 1) << i for i, row in enumerate(rows))
                for column in range(4)
            )


@lru_cache(maxsize=None)
def congruence(matrix, columns):
    """Encode H^t M H by evaluating M on pairs of columns of H."""
    rows = tuple(matrix >> (4 * i) & 15 for i in range(4))
    result = 0
    for i, left in enumerate(columns):
        covector = 0
        for j, row in enumerate(rows):
            if left >> j & 1:
                covector ^= row
        for j, right in enumerate(columns):
            result |= PARITY[covector & right] << (4 * i + j)
    return result


def orbit(space, changes):
    return {
        frozenset(congruence(matrix, columns) for matrix in space)
        for columns in changes
    }


def main():
    spaces = candidate_spaces()
    assert len(spaces) == 448
    quotient_changes = tuple(changes_of_basis((0,)))
    full_changes = tuple(changes_of_basis(range(8)))
    assert len(quotient_changes) == 168 and len(full_changes) == 1344

    remaining = spaces.copy()
    quotient_sizes = []
    while remaining:
        representative = min(remaining, key=lambda space: tuple(sorted(space)))
        class_members = orbit(representative, quotient_changes)
        assert class_members <= remaining
        remaining -= class_members
        quotient_sizes.append(len(class_members))
    assert sorted(quotient_sizes) == [7, 21, 28, 42, 42, 56, 84, 84, 84]

    remaining = spaces.copy()
    published_sizes = []
    for basis in REPRESENTATIVE_BASES:
        representative = span(basis)
        assert representative in remaining
        class_members = orbit(representative, full_changes)
        assert class_members <= remaining
        remaining -= class_members
        published_sizes.append(len(class_members))
    assert not remaining
    assert published_sizes == [56, 168, 168, 56]

    print(f"Candidate four-spaces: {len(spaces)}")
    print(f"Quotient-action orbit sizes: {sorted(quotient_sizes)}")
    print(f"Full-action orbit sizes, in Table 4 order: {published_sizes}")


if __name__ == "__main__":
    main()
