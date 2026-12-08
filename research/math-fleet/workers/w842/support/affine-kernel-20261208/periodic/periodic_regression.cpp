// Independent checks against literal enumeration of the gaps, including band
// endpoints, incomplete wheels, composite moduli and word-boundary alignment.
#define main periodic_program_main
#include "periodic.cpp"
#undef main
#include <random>
int main() {
    std::mt19937 engine(20261208);
    int positive=0, negative=0;
    for (int trial=0;trial<2500;++trial) {
        Integer lo=engine()%1500, hi=lo+engine()%2000;
        std::vector<Anchor> anchors;
        int n=trial%18;
        for (int i=0;i<n;++i) {
            int size=2+engine()%32;
            Anchor a{size,std::vector<Integer>(size)};
            for (Integer& cap:a.cap) {
                cap=(engine()%3==0)?0:Integer(engine()%(hi+200));
                a.maximum=std::max(a.maximum,cap);
            }
            anchors.push_back(std::move(a));
        }
        bool brute=true;
        for(Integer h=lo/3+1;3*h<=hi;++h) {
            bool hit=false;
            for(const auto& a:anchors) if(a.cap[(3*h)%a.size]>=3*h) hit=true;
            if(!hit) { brute=false;break; }
        }
        Integer failure=-1;
        Counts counts;
        const bool actual=cover_band(anchors,lo,hi,counts,failure);
        if(actual!=brute) return 1;
        if(actual) {
            if(counts.by_period+counts.by_word+counts.by_individual!=hi/3-lo/3) return 2;
            ++positive;
        } else {
            if(failure<=lo || failure>hi || failure%3) return 3;
            for(const auto& a:anchors) if(a.cap[failure%a.size]>=failure) return 4;
            ++negative;
        }
    }
    std::cout<<"2500 literal comparisons, "<<positive<<" covered, "<<negative<<" witnessed misses\n";
}
