#define main permanent_search_main
#include "search.cpp"
#undef main

int main() {
    for(int n=3;n<=10;n++) {
        Engine<2> e(n);
        std::vector<int> base(prime.begin(),prime.begin()+n-1),x=base;
        std::vector<cpp_int> vals;
        std::array<int,12> fac{};fac[0]=1;
        for(int i=1;i<=n;i++)fac[i]=fac[i-1]*i;
        do { vals.push_back(e.permanent(x)); } while(std::next_permutation(x.begin(),x.end()));
        auto rank=[&](const std::vector<int>& a){
            int r=0;
            for(int i=0;i<n-1;i++)
                for(int j=i+1;j<n-1;j++)
                    if(a[j]<a[i])r+=fac[n-2-i];
            return r;
        };
        int local=0, direct_bad=0,bubble_bad=0;
        auto print=[&](const char* label,const std::vector<int>& x,const std::vector<int>& next){
            std::cout<<label<<" n="<<n<<" input=";
            for(int t:x)std::cout<<t<<',';
            std::cout<<" val="<<vals[rank(x)]<<" next=";
            for(int t:next)std::cout<<t<<',';
            std::cout<<" val="<<vals[rank(next)]<<'\n';
        };
        for(int r=1;std::next_permutation(x.begin(),x.end());r++){
            int i=0;while(x[i]==base[i])i++;
            int j=std::find(x.begin()+i,x.end(),base[i])-x.begin();
            auto y=x;
            std::swap(y[i],y[j]);
            if(vals[rank(y)]>vals[r] && direct_bad++==0)print("prefix-direct-failure",x,y);
            y=x;std::swap(y[j-1],y[j]);
            if(vals[rank(y)]>vals[r] && bubble_bad++==0)print("prefix-bubble-failure",x,y);
            bool descent=false;
            for(int k=0;k<n-2&&!descent;k++)
                if(x[k]>x[k+1]){
                    y=x;std::swap(y[k],y[k+1]);
                    descent=vals[rank(y)]<vals[r];
                }
            if(!descent && local++==0)print("no-strict-adjacent-inversion-descent",x,x);
        }
        std::cout<<"n="<<n<<" inputs="<<vals.size()-1<<" direct-increases="<<direct_bad
                 <<" bubble-increases="<<bubble_bad<<" strict-descent-obstructions="<<local<<std::endl;
    }
}
