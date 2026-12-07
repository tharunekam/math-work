#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint64_t;
constexpr int points=8;
constexpr int signs=56;

struct Packet {
    std::array<Mask,4> face;
    Mask mask;
};
struct Candidate {
    Mask triples;
    std::array<Mask,3> through;
};

struct Census {
    int index[points][points][points]{};
    std::array<std::vector<Packet>,signs> closing;
    std::vector<Candidate> fives;
    std::array<std::uint64_t,57> all{}, without_cup{};
    std::uint64_t leaves=0, capfree=0, cap_and_cup_free=0;
    Mask minimizer=0;
    unsigned minimum=57;

    Mask sign(int a,int b,int c) const { return Mask(1)<<index[a][b][c]; }

    Census(){
        int next=0;
        for(int c=2;c<points;c++) for(int b=1;b<c;b++) for(int a=0;a<b;a++)
            index[a][b][c]=next++;
        for(int a=0;a<points;a++) for(int b=a+1;b<points;b++)
        for(int c=b+1;c<points;c++) for(int d=c+1;d<points;d++){
            std::array<Mask,4> f{sign(a,b,c),sign(a,b,d),sign(a,c,d),sign(b,c,d)};
            Mask mask=f[0]|f[1]|f[2]|f[3];
            closing[std::bit_width(mask)-1].push_back({f,mask});
        }
        for(unsigned subset=0;subset<(1u<<points);subset++){
            if(std::popcount(subset)!=5) continue;
            std::array<unsigned,5> pts{};
            unsigned n=0;
            for(unsigned a=0;a<points;a++) if((subset>>a)&1u) pts[n++]=a;
            Candidate candidate{};
            for(int j=1;j<=3;j++) for(int i=0;i<j;i++) for(int k=j+1;k<5;k++){
                Mask s=sign(pts[i],pts[j],pts[k]);
                candidate.through[j-1]|=s;candidate.triples|=s;
            }
            fives.push_back(candidate);
        }
    }

    bool packet_valid(Mask assignment,const Packet& p) const {
        std::array<bool,4> s;
        for(int i=0;i<4;i++) s[i]=(assignment&p.face[i])!=0;
        return (s[0]==s[1] && s[1]==s[2]) ||
               (s[0]==s[1] && s[2]==s[3]) ||
               (s[1]==s[2] && s[2]==s[3]);
    }

    void visit(int pos,Mask assignment,bool has_cap){
        if(pos==signs){
            ++leaves;
            if(has_cap) return;
            ++capfree;
            unsigned witnesses=0;bool has_cup=false;
            for(const auto& f:fives){
                has_cup|=(assignment & f.triples)==f.triples;
                if(std::all_of(f.through.begin(),f.through.end(),[&](Mask m){
                    Mask yes=m&assignment;
                    return yes==0 || yes==m;
                })) ++witnesses;
            }
            ++all[witnesses];
            if(!has_cup){
                ++cap_and_cup_free;
                ++without_cup[witnesses];
                if(witnesses<minimum){minimum=witnesses;minimizer=assignment;}
            }
            return;
        }
        for(unsigned v=0;v<=1;v++){
            Mask ext=assignment|(Mask(v)<<pos);
            bool cap=has_cap,good=true;
            for(const auto& q:closing[pos]){
                if(!packet_valid(ext,q)){good=false;break;}
                cap|=(ext&q.mask)==0;
            }
            if(good) visit(pos+1,ext,cap);
        }
    }
};

int main(){
    Census s;s.visit(0,0,false);
    std::cout<<"{\"vertices\":8,\"packet_assignments\":"<<s.leaves
             <<",\"cap_free\":"<<s.capfree<<",\"cap_and_cup_free\":"<<s.cap_and_cup_free
             <<",\"minimum_under_registered_hypotheses\":"<<s.minimum
             <<",\"one_minimizer\":"<<s.minimizer<<",\"histogram\":[";
    for(int i=0;i<=56;i++) std::cout<<(i?",":"")<<s.all[i];
    std::cout<<"],\"histogram_under_registered_hypotheses\":[";
    for(int i=0;i<=56;i++) std::cout<<(i?",":"")<<s.without_cup[i];
    std::cout<<"]}\n";
}
