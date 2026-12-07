// Enumerate both directional compatibility conditions on physical 21-point halves.
// Common census decoding, site orientation and the one-sided sieve are defined in one_sided.cpp.
#define main one_sided_entry
#include "one_sided.cpp"
#undef main
using Board = unsigned __int128;
struct Entry {
    unsigned key, absent;
    Word word;
};
struct Node { int lo,hi,zero=-1,one=-1; unsigned common=0, present=0; };
struct Index {
    const std::vector<Entry>& rows;
    std::vector<Node> nodes;
    int make(int lo,int hi) {
        int id=nodes.size();
        unsigned both=rows[lo].key, any=both;
        for(int i=lo+1;i<hi;++i){both&=rows[i].key;any|=rows[i].key;}
        nodes.push_back({lo,hi,-1,-1,both,any});
        if (any!=both) {
            unsigned split=1u<<(std::bit_width(any^both)-1);
            auto it=std::partition_point(rows.begin()+lo,rows.begin()+hi,[split](auto const& e){return !(e.key&split);});
            int mid=it-rows.begin();
            if(mid==lo||mid==hi)throw std::runtime_error("invalid sorted split");
            int a=make(lo,mid),b=make(mid,hi);
            nodes[id].zero=a;nodes[id].one=b;
        }
        return id;
    }
    template<class F> void each(int i,unsigned ban,F& visit) const {
        auto const& node=nodes[i];
        if(node.common&ban)return;
        if(!(node.present&ban)){
            for(int j=node.lo;j<node.hi;++j)visit(rows[j]);
            return;
        }
        each(node.zero,ban,visit);each(node.one,ban,visit);
    }
};
Word reverse45(Word v){
    Word out=0;
    for(unsigned j=0;j<45;++j)out=(out<<1)|((v>>j)&1);
    return out;
}
unsigned lowbit(Board x) {
    Word low=Word(x);
    return low ? std::countr_zero(low) : 64+std::countr_zero(Word(x>>64));
}
int main(int argc,char**argv){
    if(argc!=18)throw std::runtime_error("eight census paths and priors, followed by witness output");
    std::vector<unsigned> total(full+1);
    scan(argc-1,argv,[&](Word w){++total[front(w)];});down(total);
    std::vector<Entry> rows;rows.reserve(1224447);
    scan(argc-1,argv,[&](Word w){
        unsigned ban=banned(w);
        if(total[full^ban])rows.push_back({front(w),ban,w});
    });
    if(rows.size()!=1224447)throw std::runtime_error("one-sided population mismatch");
    std::sort(rows.begin(),rows.end(),[](auto const& a,auto const& b){
        return a.key!=b.key ? a.key<b.key : a.word<b.word;
    });
    Index index{rows,{}};
    index.make(0,rows.size());
    std::ofstream output(argv[17]);
    if(!output)throw std::runtime_error("could not open witness output");
    Word checked=0,coupled=0,unique=0,bad=0,diagonal=0;
    std::array<Word,30> steps{};
    for(auto const& left:rows){
        auto visit=[&](Entry const& right){
            ++checked;
            if(right.absent&left.key)return;
            ++coupled;
            if(left.word>right.word)return;
            ++unique;
            if(left.word==right.word)++diagonal;
            Board board=left.word|(Board(reverse45(right.word))<<45);
            for(unsigned d=1;d<=29;++d){
                Board starts=board&(board>>d)&(board>>(2*d))&(board>>(3*d));
                if(!starts)continue;
                unsigned a=lowbit(starts);
                if(!(a+d<45 && a+2*d>=45 && a+3*d<90))
                    throw std::runtime_error("expected a two-versus-two crossing");
                output<<left.word<<' '<<right.word<<' '<<a<<' '<<d<<'\n';
                ++steps[d];
                return;
            }
            ++bad;output<<left.word<<' '<<right.word<<" FREE\n";
        };
        index.each(0,left.absent,visit);
    }
    output.close();
    if(!output||checked!=85029263||2*unique-diagonal!=coupled)throw std::runtime_error("incomplete replay");
    std::cout<<"checked "<<checked<<" bidirectional "<<coupled<<" unordered "<<unique
             <<" self "<<diagonal<<" free "<<bad<<" index_nodes "<<index.nodes.size()<<"\nwitnesses_by_step";
    for(Word x:steps)std::cout<<' '<<x;
    std::cout<<'\n';
    return bad==0 ? 0 : 1;
}
