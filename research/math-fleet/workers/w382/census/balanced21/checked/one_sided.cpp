#include "census.hpp"

int main(int argc,char**argv) {
    std::vector<unsigned> count(full+1), survivors(full+1);
    scan(argc,argv,[&](Word w){++count[front(w)];});
    unsigned prefixes=std::count_if(count.begin(),count.end(),[](unsigned x){return x!=0;});
    down(count);
    Word forward=0,positive=0;
    std::array<unsigned,25> bins{};
    scan(argc,argv,[&](Word w){
        unsigned available=full ^ banned(w), partners=count[available];
        forward+=partners;
        ++bins[std::bit_width(partners)];
        if(partners){++positive;++survivors[front(w)];}
    });
    down(survivors);
    Word restricted=0, positive2=0;
    scan(argc,argv,[&](Word w){
        unsigned m=full ^ banned(w);
        if(!count[m])return;
        restricted+=survivors[m];
        if(survivors[m])++positive2;
    });
    std::cout<<"physical_masks 8281508\nfronts "<<prefixes<<"\nforward_pairs "<<forward
             <<"\nforward_nonempty_profiles "<<positive<<"\nrestricted_forward_pairs "<<restricted
             <<"\nremaining_one_sided_profiles "<<positive2<<"\ncounts_by_bit_width";
    for(auto x:bins)std::cout<<' '<<x;
    std::cout<<'\n';
}
