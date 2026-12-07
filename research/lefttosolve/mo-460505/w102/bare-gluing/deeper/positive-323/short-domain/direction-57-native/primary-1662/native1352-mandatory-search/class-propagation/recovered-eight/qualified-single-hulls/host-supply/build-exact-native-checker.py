"""Generate a scoped extension of the pinned stock universal vector-host checker."""
from pathlib import Path
import sys,hashlib
source,dest=map(Path,sys.argv[1:])
dest.mkdir(parents=True,exist_ok=True)
digest=lambda x:hashlib.sha256(x).hexdigest()
cpp=(source/'enumerate-host-domain.cpp').read_bytes();arc=(source/'host-domains-arc.hpp').read_bytes()
assert digest(cpp)=='7e7eeea614ceaa844170c3c60d2fed580548465588e21cb06f066e1eff3c4954'
assert digest(arc)=='5995f3f19a6c70e1877f0e7756812d2808e48b2da81d186c55b9d6062991204f'
def change(s,old,new):
    assert s.count(old)==1,old
    return s.replace(old,new)
h=arc.decode();v=cpp.decode()
h=change(h,'using Types = bitset<468>;','using Types = bitset<468>;\n#include "exact-native-filter.hpp"')
h=change(h,'    Types types;','    Types types;\n    vector<ExactChoice> exact;')
h=change(h,'    candidates.push_back(h);','''    if(!compatibleExactRows(dirs,ok,h.types,h.exact,h.positiveBlocks,h.negativeBlocks))return;
    candidates.push_back(h);''')
h=change(h,'        for(int j=0;j<13;j++)if(qs&(1<<j))carriers', '''        uint64_t exactPos=h.positiveBlocks,exactNeg=h.negativeBlocks;
        if(!h.exact.empty()){
            exactPos=exactNeg=0;
            for(const auto& model:h.exact)if(h.types.test(model.type)){
                exactPos|=model.positive;exactNeg|=model.negative;
            }
        }
        for(int j=0;j<13;j++)if(qs&(1<<j))carriers''')
h=change(h,'if(h.positiveBlocks&(uint64_t(1)<<j))carriers','if(exactPos&(uint64_t(1)<<j))carriers')
h=change(h,'if(h.negativeBlocks&(uint64_t(1)<<j))carriers','if(exactNeg&(uint64_t(1)<<j))carriers')
v=change(v,'    if(argc<5 || argc>7)', '    if(argc!=9)')
v=change(v,'if(argc==7 && string(argv[6])!="--joint-hosts")','if(string(argv[6])!="--joint-hosts")')
v=change(v,'    jointScreen=(argc==7);','    jointScreen=true;\n    loadExactBank(argv[7],argv[8]);')
v=change(v,'    if(jointScreen)propagateObligations(out);','''    if(jointScreen)propagateObligations(out);
    cerr<<"exact rows "<<exactRowsRead<<" physical required spaces "<<exactRequiredSpaces
        <<" removed unavailable "<<absentExactSpaces<<" exact supported models "<<exactModelsHit
        <<" unsigned type deletions "<<inputLabelsPruned<<"\\n";''')
(dest/'exact-native-filter.hpp').write_bytes((Path(__file__).resolve().parent/'exact-native-filter.hpp').read_bytes())
(dest/'host-domains-arc.hpp').write_text(h)
(dest/'enumerate-host-domain.cpp').write_text(v)
