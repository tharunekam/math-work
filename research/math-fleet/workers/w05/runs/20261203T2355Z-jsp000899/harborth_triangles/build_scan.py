"""Specialize Q(sqrt(3)) dot products and impose incomplete physical H8 clusters."""
from pathlib import Path
s=(Path(__file__).resolve().parents[1]/'minkowski_pentagons'/'scan.cpp').read_text()
changes=[('constexpr int N=25;','constexpr int N=24;'),('result[0]+=a*c+b*d;','result[0]+=a*c+3*b*d;'),('result[1]+=a*d+b*c-b*d;','result[1]+=a*d+b*c;'),
('Mask solution=0;','Mask solution=0;\n    array<Mask,3> cluster{};'),
('        for(auto&c:neighbors)fill(c,c+64,0);', '''        cluster.fill(0);
        for(int i=0;i<N;i++){
            int representative=i;
            for(int j=0;j<i;j++)if(C[i][j]<0){representative=j;break;}
            cluster[i%3]|=bit(representative);
        }
        for(Mask c:cluster)if(count_bits(c)!=8)throw logic_error("translated cluster lost distinct sites");
        for(auto&c:neighbors)fill(c,c+64,0);'''),
('        states++;','        states++;\n        for(Mask c:cluster)if((chosen&c)==c)return false;'),('target<=count_bits(physical)','target<=min(20,count_bits(physical))'),('cin>>n>>m;fs.resize(n);','cin>>n>>m;if(n>64)throw length_error("distance-form capacity exceeded");fs.resize(n);')]
for old,new in changes:
    assert s.count(old)==1,old
    s=s.replace(old,new)
print(s,end='')
