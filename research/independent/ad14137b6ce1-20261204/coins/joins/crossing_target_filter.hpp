// Bound the cost pairs attained by any remaining bit string, including zero extensions.
struct SignedChange {
    int p_lo=0,p_hi=0,n_lo=0,n_hi=0,s_lo=0,s_hi=0;
};
class TerminalTargets {
public:
    TerminalTargets(const std::vector<Node>& nodes,int width,int a,int d,int low,int high):
        a(a),b(d-a),d(d),low(low),high(high),envelope(width+1,std::vector<SignedChange>(nodes.size())) {
        for(int t=1;t<=width;++t) for(std::size_t i=0;i<nodes.size();++i) {
            const auto& node=nodes[i];
            if(t+node.min_depth>width)continue;
            const auto& e=envelope[t-1][node.child[0]];
            const auto& o=envelope[t-1][node.child[1]];
            auto [p,n]=node.odd_cost;
            envelope[t][i]={
                std::min(e.p_lo,o.p_lo+p),std::max(e.p_hi,o.p_hi+p),
                std::min(e.n_lo,o.n_lo+n),std::max(e.n_hi,o.n_hi+n),
                std::min(e.s_lo,o.s_lo+p-n),std::max(e.s_hi,o.s_hi+p-n)};
        }
    }
    bool hit(int p,int n,int cost,int future_price,int t,int state) const {
        const auto& r=envelope[t][state];
        int k_lo=std::max(1,(p-n+r.s_lo+d-1)/d);
        int k_hi=std::min(high/a,(p-n+r.s_hi)/d);
        int m_lo=std::max(low,(cost+d-1)/d),m_hi=std::min(high,(cost+future_price)/d);
        if(m_lo>m_hi)return false;
        for(int k=k_lo;k<=k_hi;++k){
            int lo=std::max({m_lo,p+r.p_lo-b*k,n+r.n_lo+a*k});
            int hi=std::min({m_hi,p+r.p_hi-b*k,n+r.n_hi+a*k});
            if(lo<=hi)return true;
        }
        return false;
    }
private:
    int a,b,d,low,high;
    std::vector<std::vector<SignedChange>> envelope;
};
