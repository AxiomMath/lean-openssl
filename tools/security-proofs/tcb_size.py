"""Line counts of the trusted files of a security-proof package: those outside `Proofs/`, and the
shared machine. Usage: python3 tcb_size.py <package directory>."""
import csv
import os
import sys
from pathlib import Path

package = Path(sys.argv[1]).resolve()
machine = Path(__file__).resolve().parents[2] / "security-proofs" / "machine"
rows = []
for root in (package, machine):
    for folder, dirs, files in os.walk(root):
        dirs[:] = [name for name in dirs if name not in {".lake", "Proofs"}]
        for name in files:
            if name.endswith(".lean"):
                path = Path(folder) / name
                with path.open(encoding="utf-8") as source:
                    rows.append((os.path.relpath(path, package).replace(os.sep, "/"),
                                 sum(1 for _ in source)))

writer = csv.writer(sys.stdout, lineterminator="\n")
writer.writerow(("file", "lines"))
writer.writerows(sorted(set(rows)))
writer.writerow(("total", sum(lines for _, lines in set(rows))))
