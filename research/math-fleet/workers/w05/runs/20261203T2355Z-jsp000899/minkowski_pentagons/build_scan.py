"""Reuse the audited finite subset search, changing its coefficient field and label count."""
from pathlib import Path
s=(Path(__file__).resolve().parents[1]/'minkowski_eisenstein'/'centered_grid_check.cpp').read_text()
replacements=[('using Vec=array<long long,4>;','using Field=array<long long,2>;\nusing Vec=array<Field,4>;'),('using Key=array<long long,4>;','using Key=array<Field,4>;'),('constexpr int N=49;','constexpr int N=25;'),
('long long dot(const Vec&a,const Vec&b){long long z=0;for(int i=0;i<4;i++)z+=a[i]*b[i];return z;}',
'''Field dot(const Vec &left,const Vec &right){
    Field result{};
    for(int i=0;i<4;i++){
        auto [a,b]=left[i];auto [c,d]=right[i];
        result[0]+=a*c+b*d;
        result[1]+=a*d+b*c-b*d;
    }
    return result;
}'''),('for(auto &a:l)cin>>a;', 'for(auto &a:l)cin>>a[0]>>a[1];'),('for(auto &q:v)cin>>q;', 'for(auto &q:v)cin>>q[0]>>q[1];'),('for(auto j:v)cout<<" "<<j;', 'for(auto j:v)cout<<" "<<j[0]<<" "<<j[1];')]
for old,new in replacements:
    assert s.count(old)==(2 if old=='for(auto &a:l)cin>>a;' else 1),old
    s=s.replace(old,new)
print(s,end='')
