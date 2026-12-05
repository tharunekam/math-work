// Four relative difference-family starters for the semiregular C33 action.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Mask=std::uint64_t;
using Block=std::array<int,6>;
struct Entry { Mask mask; Block row; };
constexpr Mask all=(Mask(1)<<60)-1;

struct Search {
    int difference[66][66]{};
    std::vector<Entry> a,b,c;
    std::unordered_map<Mask,std::vector<Block>> cmasks;
    std::uint64_t pairs_tested=0,solutions=0;
    std::string prefix;
    explicit Search(const std::string& output):prefix(output) {
        int count=0;
        for(int f=0;f<2;f++)for(int d=1;d<=16;d++){
            int value=d==11?-1:count++;
            for(int x=0;x<33;x++){
                const int u=f*33+x,v=f*33+(x+d)%33;
                difference[u][v]=difference[v][u]=value;
            }
        }
        for(int d=0;d<33;d++){
            int value=d%11==0?-1:count++;
            for(int x=0;x<33;x++)difference[x][33+(x+d)%33]=difference[33+(x+d)%33][x]=value;
        }
        if(count!=60)throw std::logic_error("bad count of available differences");
    }
    Block transform(const Block& row,int mult,int shift_second,int shift_both)const{
        Block result{};
        for(int i=0;i<6;i++){
            int fibre=row[i]/33,x=row[i]%33;
            result[i]=fibre*33+(mult*x+fibre*shift_second+shift_both)%33;
        }
        std::sort(result.begin(),result.end());return result;
    }
    void add(const Block& row,int weight,Mask mask){
        for(int i=1;i<weight;i++){
            if(transform(row,1,0,33-row[i])<row)return;
        }
        if(weight==1){
            // Normalizer preserving the short orbit: every unit scaling and
            // relative translation of the second fibre by a multiple of 11.
            for(int u=1;u<33;u++)if(std::gcd(u,33)==1){
                for(int shift: {0,11,22})if(transform(row,u,shift,0)<row)return;
            }
            a.push_back({mask,row});
        }else if(weight==3)b.push_back({mask,row});
        else{c.push_back({mask,row});cmasks[mask].push_back(row);}
    }
    void choose(Block& row,int depth,int weight,Mask mask){
        if(depth==6){add(row,weight,mask);return;}
        const int low=depth==weight?33:row[depth-1]+1;
        const int last=depth<weight?33-(weight-depth):66-(6-depth);
        for(int x=low;x<=last;x++){
            Mask next=mask;bool ok=true;
            for(int j=0;j<depth;j++){
                int d=difference[x][row[j]];
                if(d<0||((next>>d)&1)){ok=false;break;}
                next|=Mask(1)<<d;
            }
            if(ok){row[depth]=x;choose(row,depth+1,weight,next);}
        }
    }
    void save(const Block& A,const Block& B,const Block& C,const Block& D){
        std::set<Block> rows;
        for(int t=0;t<33;t++){
            for(const auto& row: {Block{0,11,22,33,44,55},A,B,C,D})
                rows.insert(transform(row,1,0,t));
        }
        if(rows.size()!=143)throw std::logic_error("wrong row count");
        std::array<std::array<int,66>,66> used{};
        for(const auto& row:rows)for(int j=0;j<6;j++)for(int k=0;k<j;k++)++used[row[k]][row[j]];
        for(int u=0;u<66;u++)for(int v=u+1;v<66;v++)if(used[u][v]!=1)throw std::logic_error("bad pair coverage");
        ++solutions;
        if(solutions<=50){
            std::ofstream out(prefix+std::to_string(solutions)+".txt");
            if(!out)throw std::runtime_error("cannot create candidate");
            for(const auto& row:rows)for(int j=0;j<6;j++)out<<row[j]+1<<(j<5?' ':'\n');
        }
    }
    void run(bool count_only){
        for(int weight:{1,3,4}){Block row{};row[0]=0;choose(row,1,weight,0);}
        std::cerr<<"{\"A_orbits_after_normalizer\":"<<a.size()<<",\"B_orbits\":"<<b.size()
                 <<",\"C_orbits\":"<<c.size()<<",\"C_masks\":"<<cmasks.size()<<"}\n";
        if(count_only)return;
        for(const Entry& A:a){
            std::vector<Entry> available_b,available_c;
            for(const Entry& B:b)if(!(A.mask&B.mask))available_b.push_back(B);
            for(const Entry& C:c)if(!(A.mask&C.mask))available_c.push_back(C);
            for(const Entry& B:available_b){
                const Mask used=A.mask|B.mask;
                for(const Entry& C:available_c){
                    if(B.mask&C.mask)continue;
                    ++pairs_tested;
                    const Mask last=all^(used|C.mask);
                    auto found=cmasks.find(last);
                    if(found!=cmasks.end())for(const Block& D:found->second)if(C.row<D)save(A.row,B.row,C.row,D);
                }
            }
        }
        std::cout<<"{\"complement_lookups\":"<<pairs_tested<<",\"verified_exact_covers\":"<<solutions<<"}\n";
    }
};
int main(int argc,char** argv){if(argc!=3)return 2;Search search(argv[1]);search.run(std::string(argv[2])=="count");}
