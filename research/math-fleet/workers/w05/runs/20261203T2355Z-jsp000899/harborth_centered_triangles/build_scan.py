"""Specialize the audited two-word palette solver to the Q(sqrt(3)) family."""
from pathlib import Path
s=(Path(__file__).resolve().parents[1]/'centered_pentagons'/'scan.cpp').read_text()
changes=[('constexpr int N=36;','constexpr int N=32;'),('result[0]+=a*c+b*d;','result[0]+=a*c+3*b*d;'),('result[1]+=a*d+b*c-b*d;','result[1]+=a*d+b*c;'),
('Mask solution=0;','Mask solution=0;\n    array<Mask,4> clusters{};\n    array<int,N> canonical{};'),
('        for(auto&c:neighbors)fill(c,c+128,0);','''        clusters.fill(0);
        for(int i=0;i<N;i++){
            int representative=i;
            for(int j=0;j<i;j++)if(C[i][j]<0){representative=j;break;}
            canonical[i]=representative;clusters[i%4]|=bit(representative);
        }
        for(Mask cluster:clusters)if(count_bits(cluster)!=8)throw logic_error("translated Harborth cluster lost distinct sites");
        for(auto&c:neighbors)fill(c,c+128,0);'''),
('    Mask core(){','    Mask core(Mask anchor){'),('v&=~bad;if(!(v&1))return 0;','v&=~bad;if(!(v&anchor))return 0;'),
('        states++;','        states++;\n        if(target<=24)for(Mask cluster:clusters)if((chosen&cluster)==cluster)return false;'),
('''            if(!pinned(0,physical))continue;
            Mask v=core();if(!v)continue;
            instances++;build_lines();
            if(dfs(1,v&~Mask(1),Palette{}))return true;''','''            for(int raw:{0,16}){
                int i=canonical[raw];if(raw==16&&i==canonical[0])continue;
                Mask anchor=bit(i);
                if(!pinned(i,physical))continue;
                Mask v=core(anchor);if(!v)continue;
                instances++;build_lines();
                if(dfs(anchor,v&~anchor,Palette{}))return true;
            }''')]
for a,b in changes:
    assert s.count(a)==1,a
    s=s.replace(a,b)
print(s,end='')
