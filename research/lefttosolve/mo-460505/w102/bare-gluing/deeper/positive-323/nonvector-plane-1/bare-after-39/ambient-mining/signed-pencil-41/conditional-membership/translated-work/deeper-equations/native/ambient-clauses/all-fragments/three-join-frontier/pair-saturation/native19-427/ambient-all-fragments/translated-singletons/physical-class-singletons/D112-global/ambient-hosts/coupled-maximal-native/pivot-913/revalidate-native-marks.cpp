// Match previously labeled native quadrangles to a revised geometry catalogue by their 13 axes.
#define main frozenEnumeration
#include "enumerate-host-domain.cpp"
#undef main
#include <sstream>
int main(int argc,char** argv){
    if(argc!=10)throw std::runtime_error("expected regular census inputs, old binary domain, mark TSV, checked TSV");
    if(frozenEnumeration(7,argv))return 1;
    std::ifstream prior(argv[7],std::ios::binary);
    std::vector<std::array<int,13>> original;
    while(prior.peek()!=std::ifstream::traits_type::eof()){
        std::array<int,13> row;
        for(int& v:row){
            int lo=prior.get(),hi=prior.get();
            if(lo<0||hi<0)throw std::runtime_error("incomplete old geometry");
            v=lo+(hi<<8);
        }
        original.push_back(row);
    }
    std::map<std::array<int,13>,std::pair<int,std::set<int>>> matching;
    int id=0;
    for(const auto& host:candidates)if(host.types.any()){
        std::array<int,13> row;
        for(int i=0;i<13;++i)row[i]=proj[host.axes[i]];
        auto& entry=matching[row];entry.first=id++;
        for(int i=0;i<468;++i)if(host.types[i])entry.second.insert(patterns[i].shortMask);
    }
    if(id!=int(matching.size()))throw std::runtime_error("duplicate stable host key");
    std::ifstream in(argv[8]);std::ofstream out(argv[9]);
    std::string line;std::getline(in,line);
    if(line!="pivot\tgroup\thost\tquad\tresult")throw std::runtime_error("bad source header");
    out<<"pivot\tgroup\thost\tquad\tresult\tnew_host\tactive\n";
    while(std::getline(in,line)){
        std::istringstream f(line);int pivot,g,h,q;std::string status;
        if(!(f>>pivot>>g>>h>>q>>status))throw std::runtime_error("bad source row");
        auto it=matching.find(original.at(h));
        out<<line<<'\t'<<(it==matching.end()?-1:it->second.first)<<'\t'
           <<(it!=matching.end() && it->second.second.count(q))<<'\n';
    }
    if(!out||!in.eof())throw std::runtime_error("incomplete filter");
}
