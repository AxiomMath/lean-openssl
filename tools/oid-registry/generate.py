"""Generate OpenSslOidTable.lean from OpenSSL's pinned object identifier registry."""

import re
import subprocess
import sys
import tempfile
from pathlib import Path


def registry_rows(openssl):
    objects = openssl / "crypto/objects"
    with tempfile.TemporaryDirectory() as tmp:
        macros = Path(tmp) / "obj_mac.h"
        with macros.open("wb") as out:
            subprocess.run(["perl", objects / "objects.pl", objects / "objects.txt",
                            objects / "obj_mac.num"], stdout=out, check=True)
        header = subprocess.check_output(["perl", objects / "obj_dat.pl", macros], text=True)

    table = re.search(r"^static const unsigned char so\[(\d+)\] = \{\n(.*?)^\};",
                      header, re.MULTILINE | re.DOTALL)
    if not table:
        raise ValueError("missing serialized OID table in obj_dat.h")
    offset = 0
    rows = []
    for line in table[2].splitlines():
        row = re.fullmatch(r"\s*((?:0x[0-9A-F]{2},)+)\s*/\* (\[\s*(\d+)\] OBJ_\w+) \*/", line)
        if not row or int(row[3]) != offset:
            raise ValueError(f"unexpected registry entry at offset {offset}: {line}")
        rows.append(f"  [{row[1][:-1]}], -- {row[2]}")
        offset += row[1].count(",")
    if offset + 1 != int(table[1]):
        raise ValueError("OID data length differs from the declared table size")
    return rows


def main():
    target = Path(sys.argv[1])
    revision = Path(__file__).with_name("openssl-rev").read_text().strip()
    with tempfile.TemporaryDirectory() as tmp:
        openssl = Path(tmp)
        git = ["git", "-C", openssl]
        subprocess.run([*git, "init", "-q"], check=True)
        subprocess.run([*git, "remote", "add", "origin", "https://github.com/openssl/openssl.git"],
                       check=True)
        subprocess.run([*git, "fetch", "-q", "--depth=1", "--filter=blob:none", "origin", revision],
                       check=True)
        subprocess.run([*git, "restore", f"--source={revision}", "--worktree", "--",
                        "crypto/objects", "util/perl/OpenSSL/copyright.pm"], check=True)
        rows = "\n".join(registry_rows(openssl))

    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", dir=target.parent, delete=False, encoding="utf-8") as out:
        out.write(f"""module

/-!
# OpenSSL's registered object identifiers

Generated from OpenSSL `{revision}` by `tools/oid-registry/generate.py`.

Sources: none
-/

namespace Spec.OpenSslOidRegistry

set_option maxRecDepth 100000 in
/-- DER content octets of the identifiers in OpenSSL's static registry. -/
public def knownOids : List (List UInt8) := [
{rows}
]

end Spec.OpenSslOidRegistry
""")
    Path(out.name).replace(target)


if __name__ == "__main__":
    main()
