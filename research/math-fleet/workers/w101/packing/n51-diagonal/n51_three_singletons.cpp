// Search fixed integer rectangles in a square. Each input row begins with
// side, tile count and a node budget, followed by width/height pairs.
// Without flags orientations are fixed. --rotate permits transposition
// of every tile except the largest (transpose the entire board if needed).
// --memo also caches fully impossible remaining strip schedules.
// --compact joins two half-inventories on demand and enables the cache.
// Each rotated mode optionally accepts shard, shard_count, and the number
// of already exhausted first-row choices to skip within that exact shard.
// The compact traversal uses its own stable ordering of first-row choices.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <limits>
#include <cstring>
#include <string_view>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using std::vector;

constexpr int max_cut_width = 256;
using WidthSet = std::bitset<max_cut_width+1>;
struct CutCache {
    bool live = false;
    Mask key = 0;
    WidthSet lengths;
};
struct EventKey {
    Mask unused = 0;
    unsigned short row = 0;
    unsigned char count = 0;
    std::array<std::uint16_t,64> releases{};
    bool operator==(const EventKey& other) const {
        return unused==other.unused && row==other.row && count==other.count &&
            std::memcmp(releases.data(),other.releases.data(),count*sizeof(releases[0]))==0;
    }
};
struct RowChoice { Mask used, flipped; };

struct Solver {
    int side, n;
    long long limit, visits = 0, complete_axis = 0, coordinate_visits = 0;
    bool reached_limit = false;
    vector<int> width, height, y, x, occupied_to, freed;
    vector<int> base_width, base_height, minimum_height;
    vector<vector<RowChoice>> by_width;
    vector<vector<RowChoice>> half_options[2];
    bool compact = false, memo = false;
    vector<EventKey> dead;
    long long cache_hits = 0;
    size_t available_first_rows = 0;
    bool rotate = false;
    int anchor = -1, max_dimension = 0;
    size_t first_ordinal = 0;
    vector<CutCache> cut_cache;
    long long cut_rejections = 0;
    int shard = 0, shard_count = 1;
    long long first_rows = 0, first_rows_completed = 0;
    vector<vector<int>> starts;
    Mask full;

    void subsets(int next, int sum, Mask chosen, Mask flipped) {
        if (chosen && (sum<=96 || sum==side)) by_width[sum].push_back({chosen,flipped});
        for (int i = next; i < n; ++i) {
            Mask bit=Mask(1)<<i;
            if (sum+base_width[i]<=side)
                subsets(i+1,sum+base_width[i],chosen|bit,flipped);
            if (rotate && i!=anchor && base_height[i]!=base_width[i] && sum+base_height[i]<=side)
                subsets(i+1,sum+base_height[i],chosen|bit,flipped|bit);
        }
    }

    bool place_columns(Mask unused) {
        ++coordinate_visits;
        if (++visits > limit) { reached_limit=true; return false; }
        if (!unused) return *std::min_element(occupied_to.begin(),occupied_to.end())==side;
        auto lowest = std::min_element(occupied_to.begin(),occupied_to.end());
        int col=*lowest, row=lowest-occupied_to.begin();
        if (col==side) return false;
        int run=0;
        while (row+run<side && occupied_to[row+run]==col) ++run;
        for (int i : starts[row]) {
            Mask bit=Mask(1)<<i;
            if (!(unused&bit) || height[i]>run || col+width[i]>side) continue;
            x[i]=col;
            std::fill(occupied_to.begin()+row,occupied_to.begin()+row+height[i],col+width[i]);
            if (place_columns(unused^bit)) return true;
            std::fill(occupied_to.begin()+row,occupied_to.begin()+row+height[i],col);
            if (reached_limit) return false;
        }
        return false;
    }

    void half_subsets(int group, int next, int sum, Mask chosen, Mask flipped) {
        half_options[group][sum].push_back({chosen,flipped});
        for (int i=next;i<n;i+=2) {
            Mask bit=Mask(1)<<i;
            if (sum+base_width[i]<=side)
                half_subsets(group,i+2,sum+base_width[i],chosen|bit,flipped);
            if (rotate && i!=anchor && base_height[i]!=base_width[i] && sum+base_height[i]<=side)
                half_subsets(group,i+2,sum+base_height[i],chosen|bit,flipped|bit);
        }
    }

    bool future_cuts_possible(int row, Mask unused) {
        if (side > max_cut_width) return true;
        std::uint32_t folded=static_cast<std::uint32_t>(unused ^ (unused>>32));
        std::uint32_t mixed = folded * 2654435761u;
        CutCache& entry = cut_cache[mixed >> 23];
        if (!entry.live || entry.key != unused) {
            entry.live = true;
            entry.key = unused;
            entry.lengths.reset();
            entry.lengths.set(0);
            for (Mask bits=unused; bits; bits&=bits-1) {
                int i=std::countr_zero(bits);
                WidthSet add = entry.lengths << base_width[i];
                if (rotate && i!=anchor) add |= entry.lengths << base_height[i];
                entry.lengths |= add;
            }
        }
        // At a future cut, all assigned tiles that have ended leave a known
        // total width. The rectangles still unassigned must supply that width.
        int missing=0, stop=std::min(side,row+max_dimension+1);
        for (int t=row;t<stop;++t) {
            if (freed[t]==0) continue;
            missing+=freed[t];
            if (!entry.lengths[missing]) return false;
        }
        return true;
    }

    size_t event_key(int row, Mask unused, EventKey& key) const {
        key.unused=unused; key.row=row; key.count=0;
        std::uint64_t hash=(std::uint64_t(unused)<<8)^row;
        int stop=std::min(side,row+max_dimension);
        for(int t=row;t<=stop;++t) if(freed[t]) {
            auto value=static_cast<std::uint16_t>(((t-row)<<8)|freed[t]);
            key.releases[key.count++]=value;
            hash=(hash^value)*1099511628211ull;
        }
        hash^=hash>>27;
        return hash & (dead.size()-1);
    }

    bool sweep(int row, Mask unused) {
        if (++visits>limit) { reached_limit=true; return false; }
        if (row==side) {
            if (unused) return false;
            ++complete_axis;
            starts.assign(side,{});
            for(int i=0;i<n;++i) starts[y[i]].push_back(i);
            std::fill(occupied_to.begin(),occupied_to.end(),0);
            return place_columns(full);
        }
        if (!future_cuts_possible(row,unused)) { ++cut_rejections; return false; }
        EventKey key;
        bool can_cache=memo && row>0 && side<256;
        size_t slot=0;
        if (can_cache) {
            slot=event_key(row,unused,key);
            if(dead[slot]==key) { ++cache_hits; return false; }
        }
        long long initial_projections=complete_axis;
        int need=freed[row];
        auto attempt = [&](RowChoice choice) {
            Mask chosen=choice.used;
            if ((chosen&unused)!=chosen) return false;
            if (row==0) ++first_rows;
            bool fits=true;
            for (Mask v=chosen;v;v&=v-1) {
                int i=std::countr_zero(v);
                bool turn=(choice.flipped & (Mask(1)<<i))!=0;
                width[i]=turn ? base_height[i] : base_width[i];
                height[i]=turn ? base_width[i] : base_height[i];
                if(row+height[i]>side) { fits=false; break; }
            }
            if (!fits) return false;
            for (Mask v=chosen;v;v&=v-1) {
                int i=std::countr_zero(v);
                y[i]=row;
                freed[row+height[i]]+=width[i];
            }
            int next=row+1;
            while(next<side && !freed[next]) ++next;
            bool can_continue = next!=side || ((unused^chosen)==0 && freed[side]==side);
            // Every remaining tile must fit vertically somewhere after this event.
            if (can_continue) for(Mask v=unused^chosen;v;v&=v-1) {
                if(next+minimum_height[std::countr_zero(v)]>side) { can_continue=false; break; }
            }
            if (can_continue && sweep(next,unused^chosen)) return true;
            for (Mask v=chosen;v;v&=v-1) {
                int i=std::countr_zero(v);
                freed[row+height[i]]-=width[i];
            }
            if (reached_limit) return false;
            if (row==0) ++first_rows_completed;
            return false;
        };
        if (!compact && (need<=96 || need==side)) {
            const auto& choices=by_width[need];
            size_t first=row==0 ? size_t(shard)+first_ordinal*size_t(shard_count) : 0;
            size_t stride=row==0 ? size_t(shard_count) : 1;
            for (size_t j=first;j<choices.size();j+=stride) {
                if (attempt(choices[j])) return true;
                if (reached_limit) return false;
            }
        } else {
            // Build a full row only after joining two compatible half-rows.
            // Large inventories need storage proportional to the two half lists.
            size_t offset=0;
            size_t first=size_t(shard)+first_ordinal*size_t(shard_count);
            for (int left=0;left<=need;++left) {
                const auto& ls=half_options[0][left];
                const auto& rs=half_options[1][need-left];
                if (rs.empty()) continue;
                for (RowChoice l : ls) {
                    if (row!=0 && (l.used&unused)!=l.used) continue;
                    size_t begin=0;
                    if(row==0) {
                        if(offset+rs.size()<=first) { offset+=rs.size(); continue; }
                        if(offset<first) begin=first-offset;
                        else begin=(shard_count-(offset-first)%shard_count)%shard_count;
                    }
                    size_t stride=row==0 ? size_t(shard_count) : 1;
                    for(size_t i=begin;i<rs.size();i+=stride) {
                        RowChoice r=rs[i];
                        if ((r.used&unused)!=r.used) continue;
                        if (attempt({l.used|r.used,l.flipped|r.flipped})) return true;
                        if (reached_limit) return false;
                    }
                    if(row==0) offset+=rs.size();
                }
            }
        }
        // A failed coordinate placement can depend on the past y-positions.
        // Memoize only after exhausting all projections, with none reaching
        // the upper boundary anywhere in this subtree.
        if(can_cache && !reached_limit && complete_axis==initial_projections) dead[slot]=key;
        return false;
    }

    bool run() {
        if (memo) dead.resize(1u<<18);
        full=(Mask(1)<<n)-1;
        cut_cache.resize(512);
        base_width=width; base_height=height; minimum_height=height;
        for (int i=0;i<n;++i) {
            max_dimension=std::max({max_dimension,width[i],height[i]});
            if (anchor==-1 || width[i]*height[i]>width[anchor]*height[anchor]) anchor=i;
        }
        if (rotate) for(int i=0;i<n;++i) {
            if (i!=anchor) minimum_height[i]=std::min(width[i],height[i]);
        }
        if(compact || side>96) for(int part=0;part<2;++part) {
            half_options[part].resize(side+1);
            half_subsets(part,part,0,0,0);
        }
        if (compact) {
            for(int w=0;w<=side;++w)
                available_first_rows+=half_options[0][w].size()*half_options[1][side-w].size();
        } else {
            by_width.resize(side+1); subsets(0,0,0,0);
            available_first_rows=by_width[side].size();
        }
        y.assign(n,0); x.assign(n,0); occupied_to.assign(side,0);
        freed.assign(side+1,0); freed[0]=side;
        return sweep(0,full);
    }
};


using M=std::uint64_t;
struct T{M labels;int w,h;};

#include <unordered_map>
#include <unordered_set>
struct Labels {M singles,pair_starts;bool operator==(const Labels&)const=default;};
struct KeyHash{size_t operator()(Labels k)const{return k.singles*0x9e3779b97f4a7c15ULL+(k.pair_starts^(k.pair_starts>>27))*0xc4ceb9fe1a85ec53ULL;}};
struct Geo{int k,x,y,w,h;};
std::unordered_set<Labels,KeyHash> no;
std::unordered_map<Labels,std::vector<Geo>,KeyHash> yes;
struct Trial{
 M singles;int n,small,large;long long budget;std::vector<T> pieces;std::vector<int> cumulative;
 std::uint64_t area=0,compatible=0,cacheHits=0,visits=0,partial=0,smallBoards=0,largeBoards=0,largePartial=0;
 Trial(M sk,int a,int b,long long cap):singles(sk),small(a),large(b),budget(cap){
  for(int i=1;i<=51;){M bit=M{1}<<(i-1);if(singles&bit){pieces.push_back({bit,i,i+1});++i;}else{if(i==51||(singles&(bit<<1)))throw 1;pieces.push_back({bit|(bit<<1),i+1,2*(i+1)});i+=2;}}
  n=pieces.size();cumulative.push_back(0);for(auto t:pieces)cumulative.push_back(cumulative.back()+t.w*t.h);
 }
 bool parity(M m){std::bitset<1600> p(1);int t=0;for(M v=m;v;v&=v-1){auto z=pieces[std::countr_zero(v)];int a=z.w%2?z.h/2:z.h%2?z.w/2:0;t+=a;p|=p<<a;}return t%2==0&&p[t/2];}
 bool geometry(M m,int s,std::vector<Geo>&g,bool& closed){
  std::vector<int> ids;Labels key{};Solver a{};a.side=s;a.limit=budget;a.rotate=true;
  for(M v=m;v;v&=v-1){int i=std::countr_zero(v);auto t=pieces[i];if(t.h>s)return false;
   M k=t.labels&-t.labels;if(std::has_single_bit(t.labels))key.singles|=k;else key.pair_starts|=k;
   a.width.push_back(t.w);a.height.push_back(t.h);ids.push_back(i);}
  if(no.contains(key)){++cacheHits;return false;}if(auto it=yes.find(key);it!=yes.end()){++cacheHits;g=it->second;return true;}
  a.n=ids.size();bool ok=a.run();visits+=a.visits;if(a.reached_limit){closed=false;return false;}
  if(!ok){no.insert(key);return false;}
  for(int j=0;j<a.n;j++)g.push_back({std::countr_zero(pieces[ids[j]].labels)+1,a.x[j],a.y[j],a.width[j],a.height[j]});
  yes.emplace(key,g);return true;
 }
 void test(M m){++area;M r=((M{1}<<n)-1)^m;if(!parity(m)||!parity(r))return;++compatible;
  std::vector<Geo> a,b;bool closed=true;if(!geometry(m,small,a,closed)){partial+=!closed;return;}++smallBoards;
  bool ok=geometry(r,large,b,closed);largeBoards+=ok;largePartial+=!closed;
  M orig=0;for(M v=m;v;v&=v-1)orig|=pieces[std::countr_zero(v)].labels;
  std::cout<<"positive "<<std::hex<<singles<<" "<<orig<<std::dec<<" "<<small<<" "<<large<<" "<<ok<<" "<<closed<<" ";for(auto t:a)std::cout<<t.k<<","<<t.x<<","<<t.y<<","<<t.w<<","<<t.h<<" ";
  if(ok){std::cout<<"| ";for(auto t:b)std::cout<<t.k<<","<<t.x<<","<<t.y<<","<<t.w<<","<<t.h<<" ";}
  std::cout<<std::endl;
 }
 void run(M m,int rem,int i){if(!rem){test(m);return;}if(i==0||rem<0||cumulative[i]<rem)return;
  auto t=pieces[i-1];run(m,rem,i-1);if(t.h<=small)run(m|(M{1}<<(i-1)),rem-t.w*t.h,i-1);}
};
int main(){M ss;int a,b;long long cap;while(std::cin>>std::hex>>ss>>std::dec>>a>>b>>cap){Trial d(ss,a,b,cap);if(d.parity((M{1}<<d.n)-1))d.run(0,a*a,d.n);
 std::cout<<"case "<<std::hex<<ss<<std::dec<<" "<<a<<" "<<b<<" "<<d.area<<" "<<d.compatible<<" "<<d.cacheHits<<" "<<d.visits<<" "<<d.partial<<" "<<d.smallBoards<<" "<<d.largeBoards<<" "<<d.largePartial<<"\n";}
}
