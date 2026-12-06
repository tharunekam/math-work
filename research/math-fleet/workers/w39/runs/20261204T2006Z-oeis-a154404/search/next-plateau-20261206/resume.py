# Produce a range-limited scheduling wrapper without changing the search logic.
import pathlib, sys
a,b = map(int, sys.argv[1:])
assert 0 <= a < b <= 12
s = pathlib.Path("search.cpp").read_text()
old = "for(unsigned i=0;i<p.size();i+=4)"
old2 = "std::min(i+4,unsigned(p.size()))"
old3 = "for(unsigned i=0;i<p.size();i++){std::ifstream"
assert s.count(old)==s.count(old2)==s.count(old3)==1
s=s.replace(old,f"for(unsigned i={a};i<{b};i+=4)").replace(old2,f"std::min(i+4,{b}u)").replace(old3,f"for(unsigned i={a};i<{b};i++){{std::ifstream")
pathlib.Path("search-range.cpp").write_text(s)
