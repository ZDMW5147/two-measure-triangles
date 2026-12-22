"""Reconstruct the proof table and the optional seven-position certificate.

This uses local files only. Existing files are checked before any write.
"""

from hashlib import sha256
from pathlib import Path
from io import BytesIO
import lzma
import sys

ROOT = Path(__file__).resolve().parent
FILES = {
    "lean": (
        "DegreeGrid.lean",
        13_202_809,
        "92f16d887f506f2cb0cf73a097fa8f3366ff1e0163173e398f84a769d60e8647",
        [
            (
                "DegreeGrid.lean.xz",
                "022b45d3e3ce3f02a1c0b53ecdc1d65d0f09778353d2468615ba143d7a30107e",
            )
        ],
    ),
    "seven": (
        "seven.json",
        47_333_054,
        "fc75f4fdec5b7aeb2f0b7d7911c80a95f40c2562569094b3fcdbd6ad756c3915",
        [
            (
                "seven.json.xz.01",
                "13c82c1bfebe36e0451a7026fc2647636f740ca7bd9a67c1e6d9b5a669a2f78c",
            ),
            (
                "seven.json.xz.02",
                "f5344ae822584cbd60f441ebb9b39d64b9fa2d3a14c640719fb4415deef65f76",
            ),
        ],
    ),
}


def read_checked(part, expected):
    data = (ROOT / part).read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError("Unexpected contents of " + part)
    return data


def main():
    keys = sys.argv[1:] or list(FILES)
    if not all(k in FILES for k in keys):
        raise SystemExit("Usage: python restore_data.py [lean] [seven]")
    pending = {}
    for k in keys:
        name, size, expected, parts = FILES[k]
        path = ROOT / name
        if path.exists():
            if sha256(path.read_bytes()).hexdigest() != expected:
                raise FileExistsError(
                    "Existing file differs. No changes made to " + name
                )
            print("Verified existing", name, expected)
            continue
        stream = BytesIO(b"".join(read_checked(*part) for part in parts))
        with lzma.open(stream, "rb") as z:
            data = z.read(size + 1)
        if len(data) != size or sha256(data).hexdigest() != expected:
            raise ValueError("Bad decompressed data for " + name)
        pending[path] = data

    for path, data in pending.items():
        with path.open("xb") as out:
            out.write(data)
        print("Restored", path.name, len(data), "bytes", sha256(data).hexdigest())


if __name__ == "__main__":
    main()
