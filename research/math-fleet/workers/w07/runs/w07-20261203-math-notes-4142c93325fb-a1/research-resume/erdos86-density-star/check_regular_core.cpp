// Exhaustively check the signed construction in Q4 and Q16 from its actual edges.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

const std::array<int,16> missing{0,0,2,3,3,1,2,1,1,2,1,3,3,2,0,0};
void require(bool valid){if(!valid)throw std::runtime_error("verification failed");}
int edge(int n,unsigned vertex,int dir){
    if(n==4)return missing[vertex]!=dir ? 1 : -1;
    const int length=n/4, group=dir/length;
    int outer=0;
    const unsigned mask=(1U<<length)-1;
    for(int j=0;j<4;++j)outer|=(std::popcount((vertex>>(j*length))&mask)%2)<<j;
    const int outer_sign=missing[outer]!=group ? 1 : -1;
    return outer_sign*edge(length,(vertex>>(group*length))&mask,dir%length);
}
int matching(const std::vector<unsigned>& targets,int n){
    std::array<int,16> owner;
    owner.fill(-1);
    auto augment=[&](auto&& self,int i,unsigned& seen)->bool{
        for(unsigned open=targets[i]&~seen;open;open&=open-1){
            const int j=std::countr_zero(open);unsigned bit=1U<<j;
            if(seen&bit)continue;
            seen|=bit;
            if(owner[j]<0 || self(self,owner[j],seen)){
                owner[j]=i;return true;
            }
        }
        return false;
    };
    int count=0;
    for(int i=0;i<n;++i){unsigned seen=0;if(augment(augment,i,seen))++count;}
    return count;
}
int main(){
    for(int n:{4,16}){
        const int root=n==4 ? 2 : 4, negative=(n-root)/2;
        std::vector<std::array<int,16>> signs(1U<<n);
        for(unsigned v=0;v<signs.size();++v)for(int i=0;i<n;++i)signs[v][i]=edge(n,v,i);
        int low=n,high=0;
        for(unsigned v=0;v<signs.size();++v){
            std::vector<unsigned> forwards(n),reverse(n);
            int sum=0;
            for(int i=0;i<n;++i){
                int a=signs[v][i];sum+=a;
                require(signs[v^(1U<<i)][i]==a);
                for(int j=0;j<n;++j)if(j!=i){
                    const int b=signs[v][j], outer_j=signs[v^(1U<<i)][j], outer_i=signs[v^(1U<<j)][i];
                    require(a*b*outer_j*outer_i==-1);
                    if(a<0 && b>0){
                        // Forward matching from actual outer edges. Reverse uses the opposite orientation.
                        if(outer_j>0 && outer_i>0)forwards[i]|=1U<<j;
                        else reverse[i]|=1U<<j;
                    }
                }
            }
            require(sum==root);
            require(matching(forwards,n)==negative);
            int omitted=negative-matching(reverse,n);
            require(omitted<=root/2);
            low=std::min(low,omitted);high=std::max(high,omitted);
        }
        std::cout<<"Q"<<n<<" vertices "<<signs.size()<<" sign sum "<<root
                 <<", forward uncovered 0, reverse uncovered "<<low<<".."<<high<<"\n";
    }
}
