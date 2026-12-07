"""Extend the archived square catalogue by every integer dilation of the 36 domino layouts."""
from pathlib import Path
from math import gcd
from collections import Counter
from functools import reduce
import json
import subprocess

def main():
    here = Path(__file__).resolve().parent
    catalogue = here / "square-inventories-661564.delta"
    old = (here / "catalogue_prefix_cover.cpp").read_text()
    text = old.split("int main(int argc",1)[0]
    for a,b in [
        ("void run(unsigned n) {\n    full=(Mask(1)<<n)-1;", "void run(Mask target) {\n    const unsigned n=126;full=target;"),
        ("const bool solved=visit(full,true);","const bool solved=visit(full,false);"),
        ('if (trail.size()<2) throw std::runtime_error("fewer than two tilesets");','if (trail.empty()) throw std::runtime_error("missing complementary board");'),
        ('std::cout<<n<<" "<<limit','std::cout<<hexMask(full)<<" "<<limit'),
    ]:
        assert text.count(a)==1
        text=text.replace(a,b)
    text+="Mask readHex(){std::string s;if(!(std::cin>>s))throw std::runtime_error(\"missing mask\");Mask v=0;for(char c:s){if(!(c>='0'&&c<='9')&&!(c>='a'&&c<='f'))throw std::runtime_error(\"bad mask\");v=(v<<4)|(c<='9'?c-'0':c-'a'+10);}return v;}\n"
    header = json.loads((here / "domino-windmill-64.json").read_text())
    templates = {}
    for b in header["boards"]:
        mask=int(b["mask"],16)
        ks=[i+1 for i in range(64) if mask>>i & 1]; d=reduce(gcd,ks)
        templates[tuple(k//d for k in ks)]=b["side"]//d
    assert len(templates)==30 and max(max(ks) for ks in templates)==64
    low = set(json.loads((here/"N48-55-positive-catalogue.json").read_text())["geometry"])
    dilates=set()
    high=[]
    for ks,side in templates.items():
        for t in range(1,64//max(ks)+1):
            mask=sum(3<<(2*t*k-2) for k in ks)
            if t*max(ks)<64:dilates.add(format(mask,"x"))
            else:high.append(format(((1<<128)-1)^mask,"x"))
    assert len(set(high))==5
    def run(name,source,lines):
        path=Path(name+".cpp");path.write_text(text+source)
        target=Path(name).resolve();subprocess.run(["c++","-O3","-std=c++20",str(path),"-o",str(target)],check=True)
        inp="\n".join(map(str,lines))+"\n"
        outcome=subprocess.run([str(target),str(catalogue)],input=inp,text=True,capture_output=True,check=True)
        Path(name+".stdout").write_text(outcome.stdout);Path(name+".stderr").write_text(outcome.stderr);return outcome
    new=run("mixed-through126","int main(int argc,char** argv){\n if(argc!=2)throw std::runtime_error(\"usage: cover CATALOGUE < raw-and-paired.txt\");\n auto base=readMasks(argv[1]);std::size_t extra,scaled;std::cin>>extra;for(std::size_t i=0;i<extra;++i)base.push_back(readHex());std::sort(base.begin(),base.end());base.erase(std::unique(base.begin(),base.end()),base.end());\n auto all=base;std::vector<Mask> anchors;std::cin>>scaled;\n for(std::size_t i=0;i<scaled;++i){Mask m=readHex();all.push_back(m);if(!std::binary_search(base.begin(),base.end(),m))anchors.push_back(m);}\n std::sort(all.begin(),all.end());all.erase(std::unique(all.begin(),all.end()),all.end());std::sort(anchors.begin(),anchors.end());anchors.erase(std::unique(anchors.begin(),anchors.end()),anchors.end());\n std::cerr<<\"base \"<<base.size()<<\" combined \"<<all.size()<<\" new \"<<anchors.size()<<\"\\n\";\n for(auto first:anchors){std::vector<Mask> avail;for(Mask m:all)if(!(m&first))avail.push_back(m);PrefixSearch solver(std::move(avail));std::cout<<\"anchor \"<<hexMask(first)<<\"\\n\";for(int n=1;n<=126;++n){Mask prefix=(Mask(1)<<n)-1;if(first>prefix||prefix==first||(n*(n+1)*(n+2)/3)%4)continue;std::cout<<n<<\" \";solver.run(prefix^first);}}\n}\n",[len(low),*sorted(low),len(dilates),*sorted(dilates)])
    assert "WITNESS" not in new.stdout and new.stdout.count("EXHAUSTED")==615
    available=low|dilates
    exceptional=run("mixed128","int main(int argc,char** argv){\n if(argc!=2)throw std::runtime_error(\"usage: mixed-cover CATALOGUE < extra-and-targets.txt\");\n auto all=readMasks(argv[1]);std::size_t extra,targets;std::cin>>extra;for(std::size_t i=0;i<extra;i++)all.push_back(readHex());\n std::sort(all.begin(),all.end());all.erase(std::unique(all.begin(),all.end()),all.end());std::cerr<<\"combined \"<<all.size()<<\"\\n\";\n std::cin>>targets;for(std::size_t i=0;i<targets;i++){Mask need=readHex();std::vector<Mask> valid;for(auto m:all)if((m&need)==m)valid.push_back(m);Mask possible=0;for(Mask m:valid)possible|=m;std::cerr<<\"missing \"<<hexMask(need)<<\" \"<<hexMask(need^possible)<<\"\\n\";PrefixSearch s(std::move(valid));s.run(need);}\n}\n",[len(available),*sorted(available),len(high),*high])
    assert exceptional.stdout.count("EXHAUSTED")==5
    for m in range(64,128):
        masks=set()
        for ks in templates:
            for t in range(1,m//max(ks)+1):
                if t*max(ks)>63:masks.add(sum(1<<(k*t-1) for k in ks))
        target=((1<<m)-1)^((1<<63)-1)
        by={j:[v for v in masks if v>>j&1] for j in range(63,m)}
        completions=set()
        def visit(used):
            left=target & ~used
            if not left:
                completions.add(used);return
            options=min(([v for v in by[j] if not v&used] for j in by if left>>j&1),key=len)
            for v in options:visit(used|v)
        visit(0)
        assert len(completions)==(5 if m==64 else 0)
    print("615 new-anchor cases through 126; 5 N=128 cases. No mixed cover.")
if __name__=="__main__":
    main()
