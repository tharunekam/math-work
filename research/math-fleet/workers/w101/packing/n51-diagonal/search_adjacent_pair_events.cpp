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
struct Trial{
 int unmatched,small,large;std::uint64_t budget,partitions=0,balanced=0,geometries=0,loNodes=0,hiNodes=0,loPartial=0,hiPartial=0,loPositive=0,solutions=0;std::vector<T> all;std::array<int,27> cumulative{};
 Trial(int k,int a,int b,std::uint64_t l):unmatched(k),small(a),large(b),budget(l){
   for(int i=1;i<=51;){if(i==k){all.push_back({M{1}<<(i-1),i,i+1});++i;}else{all.push_back({M{3}<<(i-1),i+1,2*(i+1)});i+=2;}}
   for(int i=0;i<26;++i)cumulative[i+1]=cumulative[i]+all[i].w*all[i].h;
 }
 bool sign(M m){
   std::bitset<1600> possible(1);int total=0;
   for(M v=m;v;v&=v-1){auto [labels,w,h]=all[std::countr_zero(v)];int z=(w%2)?h/2:(h%2)?w/2:0;total+=z;possible|=possible<<z;}
   return total%2==0&&possible[total/2];
 }
 void run(M m,int area,int count){
   if(!area){++partitions;const M full=(M{1}<<26)-1,rest=full^m;
     if(!sign(m)||!sign(rest))return;++balanced;

     Solver a{},b{};a.side=small;b.side=large;a.limit=b.limit=budget;a.rotate=b.rotate=true;
     std::vector<T> la,lb;
     for(int i=25;i>=0;--i){T t=all[i];if(m&(M{1}<<i)){if(t.h>small)return;la.push_back(t);a.width.push_back(t.w);a.height.push_back(t.h);}else{if(t.h>large)return;lb.push_back(t);b.width.push_back(t.w);b.height.push_back(t.h);}}
     a.n=la.size();b.n=lb.size();++geometries;bool yes=a.run();loNodes+=a.visits;loPartial+=a.reached_limit;
     if(a.reached_limit)std::cout<<"partial "<<std::hex<<m<<std::dec<<"\n";
     if(!yes)return;++loPositive;bool done=b.run();hiNodes+=b.visits;hiPartial+=b.reached_limit;
     std::cout<<"small "<<std::hex<<m<<std::dec<<" "<<b.visits<<" "<<done<<" "<<b.reached_limit;
     for(int i=0;i<a.n;++i)std::cout<<" "<<std::hex<<la[i].labels<<std::dec<<","<<a.x[i]<<","<<a.y[i]<<","<<a.width[i]<<","<<a.height[i];std::cout<<"\n";
     if(done){++solutions;std::cout<<"large "<<std::hex<<m<<std::dec;for(int i=0;i<b.n;++i)std::cout<<" "<<std::hex<<lb[i].labels<<std::dec<<","<<b.x[i]<<","<<b.y[i]<<","<<b.width[i]<<","<<b.height[i];std::cout<<"\n";}
     return;}
   if(!count||area<0||cumulative[count]<area)return;
   auto t=all[count-1];run(m,area,count-1);run(m|(M{1}<<(count-1)),area-t.w*t.h,count-1);
 }
};
int main(int argc,char**argv){if(argc!=5)return 2;int k=std::stoi(argv[1]),small=std::stoi(argv[2]),large=std::stoi(argv[3]);Trial d(k,small,large,std::stoull(argv[4]));
 if(d.sign((M{1}<<26)-1))d.run(0,small*small,26);std::cout<<"result "<<k<<" "<<small<<" "<<large<<" "<<d.partitions<<" "<<d.balanced<<" "<<d.geometries<<" "<<d.loNodes<<" "<<d.hiNodes<<" "<<d.loPartial<<" "<<d.hiPartial<<" "<<d.loPositive<<" "<<d.solutions<<"\n";
}
