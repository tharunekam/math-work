"""Build the independent-per-index-block omission budget into the weighted solver."""
import sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
s=s.replace('int weighted_iters=18;', 'int weighted_iters=18;\nvector<int> block_id;\nint block_count;')
s=s.replace('if(alive.empty())return true;', '''vector<int> per_block(block_count,0);
    for(int i:alive)++per_block[block_id[i]];
    if(*max_element(per_block.begin(),per_block.end())<=2)return true;''')
s=s.replace('        if(sum<total_weight)', '''        vector<int> first(block_count,0),second(block_count,0);
        for(int k=0;k<size;++k){
            int b=block_id[alive[k]],w=weights[k];
            if(w>=first[b]){second[b]=first[b];first[b]=w;}
            else if(w>second[b])second[b]=w;
        }
        for(int b=0;b<block_count;++b)sum+=first[b]+second[b];
        if(sum<total_weight)''')
s=s.replace('    if(argc!=7)return 2;', '    if(argc!=8)return 2;\n    const int width=stoi(argv[7]);')
a=s.index('    while(int(pairs.size())<n){')
b=s.index('    for(int q:primes)',a)
s=s[:a]+'''    block_count=n;
    for(int block=0;block<block_count;++block){
        int start=2+next_random()%period, t=2+next_random()%period;
        // Fix t and the parity of the Fibonacci index s in each block.
        for(int step=0;step<width;step+=2){
            int s=start+step;
            bool os=s%3!=0, ot=t%3!=0;
            if(!(os||ot)||int(os!=ot)==par)continue;
            pairs.emplace_back(s,t);block_id.push_back(block);
        }
    }
    const int row_count=pairs.size();
'''+s[b:]
s=s.replace('vector<int> alive(n),remaining','vector<int> alive(row_count),remaining')
s=s.replace('cout<<"pairs="<<n', 'cout<<"blocks="<<block_count<<" width="<<width<<" pairs="<<row_count')
Path(sys.argv[2]).write_text(s)
