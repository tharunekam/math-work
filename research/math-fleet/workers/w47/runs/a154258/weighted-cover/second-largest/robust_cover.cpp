#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <tuple>
#include <vector>

using namespace std;
using Integer = int64_t;

struct PrimeColumn {
    int prime;
    vector<uint16_t> residue;
};

struct Solver {
    vector<PrimeColumn> columns;
    vector<vector<int>> exceptional;
    int row_count, rounds, wildcard_count;
    uint64_t nodes=0, cuts=0, weighted=0, limit;

    bool search(const vector<int>& rows, const vector<int>& columns_left) {
        if (++nodes > limit) throw runtime_error("node budget exceeded");
        const int size=rows.size();
        if (size<=wildcard_count) return true;
        vector<int> local(row_count,-1);
        for(int i=0;i<size;++i) local[rows[i]]=i;

        vector<vector<int>> extra;
        for(const auto& original:exceptional){
            vector<int> live;
            for(int row:original) if(local[row]>=0) live.push_back(local[row]);
            if(int(live.size())>wildcard_count) extra.push_back(std::move(live));
        }
        for(const auto& e:extra) if(int(e.size())==size) return true;
        if(columns_left.empty()) return false;

        vector<int> weights(size,256), load(size), order(size);
        iota(order.begin(),order.end(),0);
        int pivot=-1;
        Integer pivot_cap=0, sum_caps=0, total=0;
        vector<Integer> pivot_hist;
        for(int iteration=0;;++iteration) {
            fill(load.begin(),load.end(),0);
            total=accumulate(weights.begin(),weights.end(),Integer{0});
            nth_element(order.begin(),order.begin()+wildcard_count,order.end(),
                        [&](int a,int b){return weights[a]>weights[b];});
            vector<int> winning_extra(order.begin(),order.begin()+wildcard_count);
            Integer extra_cap=0;
            for(int r:winning_extra) extra_cap+=weights[r];
            for(const auto& e:extra){
                Integer mass=0;for(int r:e) mass+=weights[r];
                if(mass>extra_cap){extra_cap=mass;winning_extra=e;}
            }
            for(int r:winning_extra)++load[r];
            sum_caps=extra_cap;
            pivot_cap=-1;
            for(int j:columns_left){
                const auto& col=columns[j];
                vector<Integer> histogram(col.prime,0);
                for(int i=0;i<size;++i) histogram[col.residue[rows[i]]]+=weights[i];
                const int bin=max_element(histogram.begin(),histogram.end())-histogram.begin();
                const auto peak=histogram[bin];
                sum_caps+=peak;
                if(peak>pivot_cap){pivot_cap=peak;pivot=j;pivot_hist=histogram;}
                if(iteration<rounds)
                    for(int i=0;i<size;++i) if(col.residue[rows[i]]==bin) ++load[i];
            }
            if(sum_caps<total){++cuts;if(iteration>0)++weighted;return false;}
            if(iteration==rounds || (iteration==0 && sum_caps>2*total))break;
            int high=*max_element(weights.begin(),weights.end());
            for(int i=0;i<size;++i){
                int w=weights[i];
                if(load[i]==0)w+=max(1,w/4);
                else if(load[i]>1)w=max(1,4*w/(3+load[i]));
                if(high>=8192)w=max(1,w/2);
                weights[i]=w;
            }
        }
        const auto threshold=max<Integer>(1,total-(sum_caps-pivot_cap));
        auto other=columns_left;
        other.erase(find(other.begin(),other.end(),pivot));
        for(int bin=0;bin<columns[pivot].prime;++bin) {
            if(pivot_hist[bin]<threshold)continue;
            vector<int> child;
            for(int i:rows) if(columns[pivot].residue[i]!=bin) child.push_back(i);
            if(search(child,other))return true;
        }
        return false;
    }
};

int main(int argc,char**argv){
    if(argc!=9)return 2;
    const int b=stoi(argv[1]), parity=stoi(argv[2]), wildcard=stoi(argv[3]);
    Solver solver;
    solver.wildcard_count=wildcard;
    solver.rounds=stoi(argv[4]);solver.limit=stoull(argv[5]);
    if(b<3 || b>=65535 || (parity!=0 && parity!=1) || wildcard<1 ||
       solver.rounds<0 || solver.rounds>100)return 2;
    ifstream shifts_file(argv[6]),classes_file(argv[7]);
    if(!shifts_file || !classes_file)return 2;
    vector<uint64_t> shifts;uint64_t value;
    while(shifts_file>>value){if(int(value%2)==parity)return 2;shifts.push_back(value);}
    solver.row_count=shifts.size();
    if(shifts.empty() || !is_sorted(shifts.begin(),shifts.end()) ||
       adjacent_find(shifts.begin(),shifts.end())!=shifts.end())return 2;
    for(int p=3;p<=b;p+=2){
        bool prime=true;for(int d=3;d*d<=p;d+=2)if(p%d==0){prime=false;break;}
        if(prime){
            PrimeColumn col{p,{}};
            for(auto n:shifts)col.residue.push_back(n%p);
            solver.columns.push_back(std::move(col));
        }
    }
    const auto large_cutoff=stoull(argv[8]);
    string line;
    while(getline(classes_file,line)){
        istringstream input(line);
        uint64_t p,r;
        if(!(input>>p>>r))return 2;
        vector<int> ids;int i;
        while(input>>i){
            if(i<0 || i>=solver.row_count || shifts[i]%p!=r)return 2;
            ids.push_back(i);
        }
        if(!is_sorted(ids.begin(),ids.end()) || adjacent_find(ids.begin(),ids.end())!=ids.end())return 2;
        if(p>large_cutoff && int(ids.size())>wildcard)solver.exceptional.push_back(std::move(ids));
    }
    vector<int> rows(shifts.size()),remaining(solver.columns.size());
    iota(rows.begin(),rows.end(),0);iota(remaining.begin(),remaining.end(),0);
    try{
        bool answer=solver.search(rows,remaining);
        cout<<"{\"parity\":"<<parity<<",\"base_bound\":"<<b<<",\"large_prime_exceeds\":"<<large_cutoff
            <<",\"wildcard_limit\":"<<wildcard<<",\"exceptional_classes\":"<<solver.exceptional.size()
            <<",\"cover\":"<<(answer?"true":"false")<<",\"nodes\":"<<solver.nodes<<",\"cuts\":"<<solver.cuts
            <<",\"weighted_cuts\":"<<solver.weighted<<"}\n";
    }catch(const exception& e){cerr<<e.what()<<" at "<<solver.nodes<<"\n";return 3;}
}
