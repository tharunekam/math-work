"""Restore the hash-pinned original W632 models and the twelve-color palettes."""
from argparse import ArgumentParser
from hashlib import sha1,sha256
from pathlib import Path
from zipfile import ZipFile

p=ArgumentParser(description=__doc__)
p.add_argument("research",type=Path,help="research/lefttosolve/Erdos19.erdos_19")
p.add_argument("output",type=Path)
args=p.parse_args()
for rank,blob,palette_sha in [
    ("rank-ten","8c6c32d5125d2b6b897d5d35c0daf163a2559c6f","8b2be15194b10f6ec49a40856e00a5b81fc36beb6e30c61acc4f69606d11b148"),
    ("rank-eleven","0ee402402929719ea8a35e89184e3157912fcc06","8b36babaf25b60a50c66c941c012d027809264e8c408abcdd429efeb61971098")]:
    archive=args.research/"support-twelve-kernel-colorings"/rank/"sources-and-complete-checker-receipts.zip"
    data=archive.read_bytes()
    assert sha1(f"blob {len(data)}\0".encode()+data).hexdigest()==blob
    codes=(args.research/"twelve-color-completions"/rank/"codes-12.txt").read_bytes()
    assert sha256(codes).hexdigest()==palette_sha
    folder=args.output/rank
    folder.mkdir(parents=True,exist_ok=True)
    with ZipFile(archive) as z:
        (folder/"models.txt").write_bytes(z.read("models.txt"))
    (folder/"codes-12.txt").write_bytes(codes)
