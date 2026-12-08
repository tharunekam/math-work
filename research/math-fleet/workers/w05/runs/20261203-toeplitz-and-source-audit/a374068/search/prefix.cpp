#define main permanent_search_main
#include "search.cpp"
#undef main

template<int N>bool check(int n,int trials) {
    Engine<N> e(n);
    std::mt19937_64 rng(374068ull*n+152);
    std::vector<int> base(prime.begin(),prime.begin()+n-1),x=base;
    int checked=0,equal=0;
    for(int i=0;i<n-2;i++)for(int k=0;k<trials;k++){
        x=base;
        do {std::shuffle(x.begin()+i,x.end(),rng);}while(x[i]==base[i]);
        int j=std::find(x.begin()+i+1,x.end(),base[i])-x.begin();
        auto p=e.permanent(x);
        std::swap(x[i],x[j]);
        auto q=e.permanent(x);
        checked++;if(q==p)equal++;
        if(q>p){
            std::cout<<"direct prefix sorting increased permanent at matrix order "<<n
                     <<" candidate before="<<p<<" after="<<q<<" lower baseline="<<e.permanent(base)<<'\n';
            std::swap(x[i],x[j]);for(int a:x) std::cout<<a<<',';
            std::cout<<" swap 0-based indices "<<i<<','<<j<<std::endl;
            return false;
        }
    }
    std::cout<<"n="<<n<<" random_prefix_exchanges="<<checked<<" equal="<<equal<<" increases=0"<<std::endl;
    return true;
}
int main(){
    for (int n=11;n<=15;n++) if(!check<2>(n,200))return 0;
    for (int n=16;n<=20;n++) if(!check<3>(n,n<=17?30:8))return 0;
    return 0;
}
