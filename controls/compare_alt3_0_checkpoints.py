"""Compare cumulative Alt3[0] Branch 3 counters of the CPU (08) and T4 (09) runs with the A100 log."""
import re, sys
from pathlib import Path

PROGRESS = re.compile(r"\] (\d+) / \d+ .*3D_B=(\d+)\(max=(\d+)\) 3D_A=(\d+)\(max=(\d+)\) \| 4D_ANY=(\S+)")

def class0(path):
    counts, current = {}, None
    for line in Path(path).read_text().splitlines():
        header = re.search(r"ci=(\d+): ", line)
        if header and "Aut-orbits" in line:
            current = int(header[1])
        match = PROGRESS.search(line)
        if match and current == 0:
            counts[int(match[1])] = match.groups()[1:]
    return counts

a100 = class0(sys.argv[1])
for label, path in (("CPU 08", sys.argv[2]), ("T4 09", sys.argv[3])):
    other = class0(path)
    shared = sorted(a100.keys() & other.keys())
    bad = [k for k in shared if a100[k] != other[k]]
    print(f"{label}: {len(shared)} shared checkpoints {shared}; mismatches {bad}")
    if bad or not shared:
        sys.exit(1)
print("All shared cumulative counters agree with the A100 log.")
