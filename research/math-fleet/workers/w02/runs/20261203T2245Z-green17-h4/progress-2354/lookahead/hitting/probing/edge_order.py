from pathlib import Path
p=Path(__file__).resolve().parent
s=(p.parent/'hitting.cpp').read_text()
s='#include <random>\n#include <numeric>\n'+s
old='    if(read!=declared)throw std::runtime_error("clause count");'
new=old+'''
    unsigned mode=std::getenv("H4_EDGE_MODE") ? std::stoi(std::getenv("H4_EDGE_MODE")) : 0;
    if(mode){
      std::vector<unsigned> order(edges.size());
      std::iota(order.begin(),order.end(),0);
      std::vector<int> spans(edges.size()),centre(edges.size()),rank(edges.size());
      for(size_t i=0;i<edges.size();++i){
        int first=n,last=-1;edges[i].each([&](int x){first=std::min(first,x);last=std::max(last,x);});
        spans[i]=last-first;centre[i]=std::abs(first+last+1-n);
      }
      if(mode==4)std::shuffle(order.begin(),order.end(),std::mt19937(15876));
      else std::stable_sort(order.begin(),order.end(),[&](int i,int j){
        if(mode==1)return spans[i]>spans[j];
        if(mode==2)return centre[i]<centre[j];
        if(mode==3)return centre[i]>centre[j];
        return spans[i]!=spans[j]?spans[i]>spans[j]:centre[i]<centre[j];
      });
      auto old_edges=edges;for(auto& e:contains)e=Edges{};
      for(size_t i=0;i<order.size();++i){
        edges[i]=old_edges[order[i]];
        edges[i].each([&](int x){contains[x].put(i);});
      }
    }'''
assert s.count(old)==1
(p/'hitting_edge.cpp').write_text(s.replace(old,new))
