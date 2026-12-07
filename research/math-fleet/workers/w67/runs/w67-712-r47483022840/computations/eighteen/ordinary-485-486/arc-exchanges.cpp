#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Mask=unsigned;
using Rows=std::array<Mask,18>;
constexpr Mask all=(1u<<18)-1;
struct Template {Rows rows;int id;};
bool multipartite(const std::string& w,const Rows& r){
    Rows in{},blank{};for(int i=0;i<18;i++)for(Mask m=r[i];m;m&=m-1)in[std::countr_zero(m)]|=1u<<i;
    for(int i=0;i<18;i++)blank[i]=all&~(r[i]|in[i]|1u<<i);
    for(int i=0;i<18;i++)for(Mask s=blank[i];s;s&=s-1){
        int j=std::countr_zero(s);
        if((blank[i]|1u<<i)!=(blank[j]|1u<<j))return false;
        Mask a=r[i]&in[j],b=r[j]&in[i];
        for(;a;a&=a-1)if(blank[std::countr_zero(a)]&b)return false;
    }
    int t=0;for(int i=0;i<18;i++)for(int j=i+1;j<18;j++)for(int k=j+1;k<18;k++)if(w.at(t++)=='1'){
        Mask s=1u<<i|1u<<j|1u<<k;
        for(int v:{i,j,k})if(std::popcount(r[v]&s)>1||!((r[v]|in[v])&s))return false;
    }
    return true;
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    std::ifstream file(argv[1]);std::string w;
    std::vector<std::string> words;while(std::getline(file,w))words.push_back(w);
    std::ofstream status(argv[2]),edges(argv[3]);
    if(!status||!edges||words.size()!=823)return 3;
    std::vector<std::vector<Template>> groups(823);
    int group,n=0,good=0;long long moves=0;
    while(std::cin>>group){
        Rows r;for(auto& s:r)if(!(std::cin>>s))return 4;
        bool trusted=multipartite(words.at(group),r);
        status<<n<<' '<<group<<' '<<trusted<<'\n';good+=trusted;
        for(const auto& old:groups.at(group)){
            int x=-1,y=-1,z=-1,t=-1;
            bool near=true;
            for(int i=0;i<18&&near;i++){
                Mask lost=old.rows[i]&~r[i],added=r[i]&~old.rows[i];
                if(lost){if(x>=0||!std::has_single_bit(lost))near=false;else{x=i;y=std::countr_zero(lost);}}
                if(added){if(z>=0||!std::has_single_bit(added))near=false;else{z=i;t=std::countr_zero(added);}}
            }
            if(near&&x>=0&&z>=0){edges<<old.id<<' '<<n<<' '<<x<<' '<<y<<' '<<z<<' '<<t<<'\n';++moves;}
        }
        groups[group].push_back({r,n++});
    }
    if(n!=32891||good!=14464)return 5;
    std::cout<<"assignments "<<n<<" directly certified "<<good<<" single exchanges "<<moves<<'\n';
}
