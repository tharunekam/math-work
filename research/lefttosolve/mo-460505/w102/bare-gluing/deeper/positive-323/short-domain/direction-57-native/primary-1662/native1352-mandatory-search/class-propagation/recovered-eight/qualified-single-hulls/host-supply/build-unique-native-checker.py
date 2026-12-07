"""Build stock enumerator plus the exact native table gate and optional unique-root report."""
from pathlib import Path
import subprocess,sys
source,dest=map(Path,sys.argv[1:3]);root=Path(__file__).resolve().parent
subprocess.run([sys.executable,str(root/'build-exact-native-checker.py'),str(source),str(dest)],check=True)
arc=dest/'host-domains-arc.hpp';s=arc.read_text();needle='void propagateObligations(ofstream& out){';assert s.count(needle)==1
s=s.replace(needle,'const char *uniqueCountsPath=nullptr,*uniqueOutputPath=nullptr;\n#include "unique-signed-consequences.hpp"\n'+needle)
needle='    for(const auto& h:candidates)if(h.types.any()){';assert s.count(needle)==1
arc.write_text(s.replace(needle,'    projectUnique(candidates,uniqueCountsPath,uniqueOutputPath);\n'+needle))
source=dest/'enumerate-host-domain.cpp';s=source.read_text();assert s.count('if(argc!=9)')==1 and s.count('    jointScreen=true;')==1
source.write_text(s.replace('if(argc!=9)','if(argc!=11)').replace('    jointScreen=true;','    jointScreen=true; uniqueCountsPath=argv[9];uniqueOutputPath=argv[10];'))
(dest/'unique-signed-consequences.hpp').write_bytes((root/'unique-signed-consequences.hpp').read_bytes())
