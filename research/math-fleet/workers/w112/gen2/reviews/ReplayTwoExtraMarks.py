"""Replay the signed physical fallback cases with a separate integer rank checker."""

from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile


directory = Path(__file__).resolve().parent
source = (directory.parent / "TwoExtraMarks.cpp").read_bytes()
assert sha256(source).hexdigest() == "76329ad2840e8a09281a36234c91587f9bbc52949370426ab70d63eace47aea9"

# Add a witness-stream serializer at the success return. Leave all search and
# pivot decisions untouched. Print original row and column simplex masks.
needle = "      return true;\n    }\n    int score"
serializer = r'''      cerr<<k<<" "<<L<<" "<<faces.size();
      for(int f:faces)cerr<<" "<<f;
      cerr<<" "<<rank;
      vector<Word> rr(rowIds.size()),cc(colIds.size());
      for(auto [mask,id]:rowIds)rr[id]=mask;
      for(auto [mask,id]:colIds)cc[id]=mask;
      for(int a:selectedRows)cerr<<" "<<rr[a];
      for(int a:selectedCols)cerr<<" "<<cc[a];
      cerr<<"\n";
'''
text = source.decode()
assert text.count(needle) == 1
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    (work / "emit.cpp").write_text(text.replace(needle,serializer+needle))
    common = ["g++","-std=c++17","-O3"]
    subprocess.run(common+[str(work/"emit.cpp"),"-o",str(work/"emit")],check=True)
    subprocess.run(common+[str(directory/"ExactPhysicalRanks.cpp"),"-o",str(work/"audit")],check=True)
    stream = work/"witnesses.txt"
    with stream.open("wb") as output:
        for k in range(5,9):
            for cycle in (3,4):
                subprocess.run([str(work/"emit"),str(k),str(cycle)],check=True,stderr=output)
    assert sha256(stream.read_bytes()).hexdigest() == "6d235a6fe7f4174c3be39ffbc99821dd2d9d1440991f510bf4aaba3b59cdb165"
    with stream.open("rb") as data:
        result = subprocess.check_output([str(work/"audit")],stdin=data,text=True)
    assert result.strip() == "exact_rank_and_determinant 3830 positive 1964 negative 1866"
    print(result,end="")
