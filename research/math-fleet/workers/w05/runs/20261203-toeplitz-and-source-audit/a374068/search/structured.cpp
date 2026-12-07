#define main permanent_search_main
#include "search.cpp"
#undef main

struct Ratio {
    cpp_int numerator, denominator;
    bool operator<(const Ratio& other) const {
        return numerator*other.denominator < other.numerator*denominator;
    }
};

template<int N> bool run(int n) {
    Engine<N> e(n);
    std::vector<int> base(prime.begin(),prime.begin()+n-1);
    std::vector<int> best_order;Ratio global{1,0};
    int checks=0;
    auto score=[&](std::vector<int> x) {
        ++checks;
        auto before=e.permanent(x);std::swap(x[0],x[1]);
        auto after=e.permanent(x);return Ratio{before,after};
    };
    auto report=[&](const std::vector<int>& x,const Ratio& s){
        std::cout<<"n="<<n<<" prefix_k=1 j=2 order=";
        for(auto a:x)std::cout<<a<<',';
        std::cout<<" before="<<s.numerator<<" after="<<s.denominator
                 <<" relative_gap="<<std::setprecision(10)<<cpp_int(s.numerator-s.denominator).get_d()/s.denominator.get_d()
                 <<" evaluations="<<checks<<std::endl;
    };
    for(int first: {1,(n-2)/2,n-2}) for(int flip_even=0;flip_even<2;flip_even++)
    for(int flip_odd=0;flip_odd<2;flip_odd++){
        std::vector<int> rest=base;
        rest.erase(rest.begin()+first);rest.erase(rest.begin());
        std::vector<int> x=base,evens,odds;
        x[0]=base[first];x[1]=2;
        for(int i=2;i<n-1;i++)if(i%2)evens.push_back(i);else odds.push_back(i);
        if(flip_even)std::reverse(evens.begin(),evens.end());
        if(flip_odd)std::reverse(odds.begin(),odds.end());
        int z=0;for(int i:evens)x[i]=rest[z++];for(int i:odds)x[i]=rest[z++];
        auto s=score(x);
        if(s.numerator<s.denominator){report(x,s);return false;}
        if(s<global){global=s;best_order=x;}
    }
    // Optimize the single exchange under attack, using exact cross-multiplied ratios.
    for(int pass=0;pass<8;pass++) {
        auto x=best_order;
        bool improved=false;
        for(int i=0;i<n-1;i++)if(i!=1)for(int j=i+1;j<n-1;j++)if(j!=1){
            std::swap(x[i],x[j]);auto s=score(x);
            if(s.numerator<s.denominator){report(x,s);return false;}
            if(s<global){global=s;best_order=x;improved=true;}
            std::swap(x[i],x[j]);
        }
        if(!improved)break;
    }
    report(best_order,global);return true;
}

int main(int argc,char** argv){
    int lo=argc>1?std::stoi(argv[1]):11;
    int hi=argc>2?std::stoi(argv[2]):17;
    for(int n=lo;n<=hi;n++)
        if(!(n<=15?run<2>(n):run<3>(n)))break;
    return 0;
}
