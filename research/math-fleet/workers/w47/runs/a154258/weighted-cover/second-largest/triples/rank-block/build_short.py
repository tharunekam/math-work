"""Grant an extra prime any k arbitrary surviving sample rows."""
import sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
s=s.replace('int weighted_iters=18;','int weighted_iters=18;\nint free_count=0;')
s=s.replace('if(alive.empty())return true;','if(int(alive.size())<=free_count)return true;')
s=s.replace('        if(sum<total_weight)', '''        auto sorted=weights;
        nth_element(sorted.begin(),sorted.begin()+free_count,sorted.end(),greater<int>());
        sum+=accumulate(sorted.begin(),sorted.begin()+free_count,int64_t{0});
        if(sum<total_weight)''')
s=s.replace('    if(argc!=7)return 2;','    if(argc!=8)return 2;\n    free_count=stoi(argv[7]);\n    if(free_count<0)return 2;')
s=s.replace('cout<<"pairs="<<n','cout<<"wildcard="<<free_count<<" pairs="<<n')
Path(sys.argv[2]).write_text(s)
