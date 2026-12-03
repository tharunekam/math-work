// Exact finite diagnostics on the reviewed quotient indexing; no formal-checker claims.
#include "quotient_index.hpp"
#include <array>
#include <fstream>
#include <map>
#include <tuple>

using Node = uint32_t;
using Counts = std::vector<int>;
static void require(bool cond, const std::string& reason) {
    if (!cond) throw std::runtime_error(reason);
}
static Counts expected_vector() {
    size_t len;
    if (!(std::cin>>len) || len>1000) throw std::runtime_error("missing saved histogram");
    Counts result(len);
    for (auto& val:result) if (!(std::cin>>val)) throw std::runtime_error("malformed histogram");
    return result;
}
struct Graph {
    Node n;
    Quotient index;
    Node size;
    std::vector<Node> rotation;
    std::vector<uint8_t> dist, face_level, face_rep;
    Counts layers, translations, rotated, full;

    Node t(Node v) const { return (v+1)%n ? v+1 : v+1-n; }
    Node t_inv(Node v) const { return v%n ? v-1 : v+n-1; }
    Node r(Node v) const { return t(rotation[v]); }
    std::array<Node,3> adjacent(Node v) const { return {rotation[v],t(v),t_inv(v)}; }

    explicit Graph(Node modulus):n(modulus),index(modulus),size(index.size()),rotation(size),
                dist(size,255),face_level(size),face_rep(size) {
        for (Node v=0;v<size;++v) rotation[v]=index.rotation_neighbor(v/n,v%n);
        for (Node v=0;v<size;++v) require(rotation[rotation[v]]==v && rotation[v]!=v &&
            rotation[v]!=t(v) && rotation[v]!=t_inv(v), "violated simple cubic adjacency");
        std::vector<Node> queue;
        queue.reserve(size);
        Node id=index.identity();
        queue.push_back(id); dist[id]=0;
        for (Node i=0;i<queue.size();++i) {
            Node v=queue[i];
            for (Node w:adjacent(v)) if (dist[w]==255) {
                require(dist[v]<254,"distance byte overflow");
                dist[w]=dist[v]+1;
                queue.push_back(w);
            }
        }
        require(queue.size()==size,"incomplete distance table");
        layers.resize(1+*std::max_element(dist.begin(),dist.end()));
        translations.resize(layers.size()); rotated.resize(layers.size());
        auto tr=Node(index.identity_rank()),st=Node(index.rotation_rank());
        for (Node v=0;v<size;++v) {
            ++layers[dist[v]];
            if (v/n==tr) ++translations[dist[v]];
            if (v/n==st) ++rotated[dist[v]];
        }
        full.resize(layers.size()+1);
        for (size_t d=0;d<layers.size();++d) {
            full[d]+=2*layers[d]-translations[d];
            full[d+1]+=rotated[d];
        }
        if (!full.back()) full.pop_back();
        require(expected_vector()==layers,"quotient histogram differs from saved run");
        require(expected_vector()==translations,"translation histogram differs from saved run");
        require(expected_vector()==rotated,"rotated-translation histogram differs from saved run");
        require(expected_vector()==full,"full-group histogram differs from saved run");

        Node faces=0;
        std::vector<uint8_t> s_uses(size), t_uses(size);
        for (Node v=0;v<size;++v) {
            Node x=r(v), y=r(x);
            require(r(y)==v && x!=v && y!=v && x!=y,"wrong order of st");
            if (x<v || y<v) continue;
            std::array<Node,6> corners={v,rotation[v],x,rotation[x],y,rotation[y]};
            std::sort(corners.begin(),corners.end());
            require(std::adjacent_find(corners.begin(),corners.end())==corners.end(),"degenerate native face");
            uint8_t m=255;
            for (Node w:corners) m=std::min(m,dist[w]);
            face_rep[v]=1; face_level[v]=face_level[x]=face_level[y]=m;
            for (Node w : {v,x,y}) {
                ++t_uses[rotation[w]];
                ++s_uses[std::min(w,rotation[w])];
            }
            ++faces;
        }
        require(uint64_t(faces)*3==size,"native face count mismatch");
        for (Node v=0;v<size;++v) {
            // The private T-edge from vs to (vs)t=vr belongs to v<r>.
            require(t_uses[v]==1 && s_uses[v]==(v<rotation[v]?2:0),
                    "native face edge incidence failed");
            require(face_level[v]==face_level[r(v)],"native face indexing failed");
        }
    }
};

// Each class stores the complete multiset of component statistics losslessly.
// Names and tuple order are recorded in the run metadata.
enum Stat { V,E,F,beta,tau,J,Cover,Shared,Horizontal,Layer,Next,Far,B0,B2,Bound,Count };
using Sig=std::array<int,Count>;

static void stats(const Graph& g,unsigned d,std::vector<uint8_t>& mark,std::vector<Node>& pending) {
    std::map<Sig,int> classes;
    int max_tau=0, comps=0, max_J=0, pos_bounds=0, sum_bounds=0;
    int vertices=0,edges=0,faces=0,cycles=0,ranks=0,js=0,hs=0,covered=0;
    int total_delta=0, positive_deltas=0;
    for (Node start=0;start<g.size;++start) {
        if (g.dist[start]<d || mark[start]==d) continue;
        mark[start]=d; pending.clear(); pending.push_back(start);
        Sig a{};
        while (!pending.empty()) {
            Node v=pending.back(); pending.pop_back(); ++a[V];
            int degree=0;
            for (Node w:g.adjacent(v)) {
                if (g.dist[w]<d) continue;
                ++degree;
                a[E] += (v<w);
                if (mark[w]!=d) { mark[w]=d; pending.push_back(w); }
            }
            if (g.dist[v]==d) { ++a[Layer]; a[B0]+=degree==0; a[B2]+=degree==2; }
            else if (g.dist[v]==d+1) ++a[Next]; else ++a[Far];
            if (g.face_rep[v] && g.face_level[v]>=d) ++a[F];
            Node w=g.rotation[v];
            if (v<w && g.dist[w]>=d) {
                bool left=g.face_level[v]>=d, right=g.face_level[w]>=d;
                bool horizontal=(g.dist[v]==d+1 && g.dist[w]==d+1);
                a[Horizontal]+=horizontal;
                a[Shared]+=(left && right);
                a[Cover]+=(left || right);
                a[J]+=(left || right) && horizontal;
            }
        }
        a[beta]=a[E]-a[V]+1; a[tau]=a[beta]-a[F];
        a[Bound]=2*a[tau]+a[Shared]-a[F]-2+a[B0]+a[J];
        int delta=a[Next]-a[Layer];
        require(a[tau]>=0 && a[Cover]==3*a[F]-a[Shared], "face independence or covered-pair identity failed");
        if (d) {
            require(delta==2*a[beta]-2+a[B0]-a[B2]-a[Far],"degree identity failed");
            require(delta<=a[Bound],"Euler and horizontal-pair bound failed");
            if (!(g.n%2)) {
                require(!a[Horizontal] && (a[tau]>1 || delta<=0) && (a[tau]>0 || delta<0),
                        "even-level terminal comparison failed");
            }
        }
        require(a[Layer]+a[Next]+a[Far]==a[V],"boundary partition failed");
        ++classes[a]; ++comps;
        max_tau=std::max(max_tau,a[tau]); max_J=std::max(max_J,a[J]);
        pos_bounds+=a[Bound]>0; sum_bounds+=a[Bound]; positive_deltas+=delta>0;
        vertices+=a[V];edges+=a[E];faces+=a[F];cycles+=a[beta];ranks+=a[tau];
        js+=a[J];hs+=a[Horizontal];covered+=a[Cover];total_delta+=delta;
    }
    int h=g.layers[d], next=(d+1<g.layers.size()?g.layers[d+1]:0);
    require(total_delta==next-h,"component boundaries disagree with the quotient histogram");
    if (!d) require(uint64_t(vertices)==g.size && edges==3*vertices/2 && faces==vertices/3 &&
                    comps==1,"whole graph global counts failed");
    std::cout<<"{\"n\":"<<g.n<<",\"d\":"<<d<<",\"h\":"<<h<<",\"next_h\":"<<next
        <<",\"tail_vertices\":"<<vertices<<",\"tail_edges\":"<<edges<<",\"faces\":"<<faces
        <<",\"components\":"<<comps<<",\"beta_sum\":"<<cycles<<",\"tau_sum\":"<<ranks
        <<",\"tau_max\":"<<max_tau<<",\"covered_pairs\":"<<covered
        <<",\"horizontal_s_pairs_at_d_plus_1\":"<<hs<<",\"J\":"<<js<<",\"J_max\":"<<max_J
        <<",\"Euler_bound_sum\":"<<sum_bounds<<",\"positive_bounds\":"<<pos_bounds
        <<",\"positive_local_deltas\":"<<positive_deltas<<",\"component_classes\":[";
    bool comma=false;
    for (const auto& p:classes) {
        if (comma) std::cout<<',';
        comma=true;
        std::cout<<'['<<p.second;
        for (int value:p.first) std::cout<<','<<value;
        std::cout<<']';
    }
    std::cout<<"]}"<<std::endl;
}
int main(int argc,char** argv) {
    if (argc!=3) return 64;
    int n=std::stoi(argv[1]);
    if (n!=5 && n!=40 && n!=193 && n!=194) return 64;
    Graph g(n);
    std::ofstream distances(argv[2],std::ios::binary);
    distances.write(reinterpret_cast<const char*>(g.dist.data()),g.dist.size());
    distances.close();
    require(bool(distances),"distance output failed");
    std::vector<uint8_t> mark(g.size,255);
    std::vector<Node> pending;
    for (unsigned d=0; d<g.layers.size(); ++d) stats(g,d,mark,pending);
}
