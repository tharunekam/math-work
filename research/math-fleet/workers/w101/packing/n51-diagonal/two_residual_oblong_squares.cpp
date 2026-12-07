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


#include <algorithm>
#include <cmath>
struct OblongSplit{
 Mask inventory;int a,b;long long limit;std::vector<int> k;
 long long allocations=0,balance=0,corners=0,events=0,partial=0,first_ok=0,both=0;
 std::vector<std::vector<Mask>> low;
 OblongSplit(Mask inv,int x,int y,long long cap):inventory(inv),a(x),b(y),limit(cap),low(a*a+1){for(Mask v=inv;v;v&=v-1)k.push_back(std::countr_zero(v)+1);}
 bool parity(Mask mask)const{std::bitset<2048>s(1);int total=0;for(Mask v=mask;v;v&=v-1){int u=std::countr_zero(v)+1,half=(u+1)/2;total+=half;s|=s<<half;}return !(total&1)&&s[total/2];}
 // A short oblong can cover only one board corner. The perpendicular boundary
 // scans at that corner use disjoint remaining labels, so their span sums must
 // be jointly attainable. Each summand may be k or k+1 on either scan.
 bool corner(Mask labels,int side)const{
   int possible=0;for(Mask x=labels;x;x&=x-1){
    int corner=std::countr_zero(x)+1;Mask rest=labels^(x&-x);
    int xGoal=side-corner,yGoal=xGoal-1;
    std::vector<std::bitset<217>> sums(xGoal+1);sums[0].set(0);
    for(Mask v=rest;v;v&=v-1){int u=std::countr_zero(v)+1;for(int j=xGoal;j>=0;--j){
     auto old=sums[j];sums[j]|=(old<<u)|(old<<(u+1));if(j>=u)sums[j]|=sums[j-u];if(j>u)sums[j]|=sums[j-u-1];
    }if(sums[xGoal][yGoal])break;}
    if(sums[xGoal][yGoal]&&++possible==4)return true;
   }return false;
 }
 bool pack(Mask m,int side,std::vector<std::array<int,5>>&points,bool&complete){
   Solver s{};s.side=side;s.rotate=true;s.limit=limit;s.n=std::popcount(m);
   std::vector<int> ids;for(Mask v=m;v;v&=v-1){int i=std::countr_zero(v)+1;ids.push_back(i);s.width.push_back(i);s.height.push_back(i+1);}
   bool ok=s.run();events+=s.visits;if(s.reached_limit){complete=false;return false;}
   if(ok)for(int j=0;j<s.n;++j)points.push_back({ids[j],s.x[j],s.y[j],s.width[j],s.height[j]});return ok;
 }
 void test(Mask left){++allocations;Mask right=inventory^left;if(!parity(left)||!parity(right))return;++balance;
  Mask first=left,second=right;int u=a,v=b;if(std::popcount(second)<std::popcount(first)){std::swap(first,second);std::swap(u,v);}
  if(!corner(first,u)||!corner(second,v))return;++corners;
  std::vector<std::array<int,5>> pa,pb;bool complete=true;bool ok=pack(first,u,pa,complete);
  if(ok){++first_ok;ok=pack(second,v,pb,complete);}
  if(!complete)++partial;if(ok)++both;
  if(ok||!complete){std::cout<<(ok?"witness ":"partial ")<<std::hex<<left<<std::dec;
   if(ok)for(const auto& p:{pa,pb}){std::cout<<" /";for(auto t:p)std::cout<<" "<<t[0]<<","<<t[1]<<","<<t[2]<<","<<t[3]<<","<<t[4];}
   std::cout<<std::endl;}
 }
 void half(int i,int end,Mask m,int ar,bool first,int shard,int mod){if(ar>a*a)return;
  if(i==end){
    if(first)low[ar].push_back(m);else if((m*0x9e3779b97f4a7c15ULL>>56)%mod==static_cast<unsigned>(shard)){for(Mask z:low[a*a-ar])test(z|m);}
    return;}
  half(i+1,end,m,ar,first,shard,mod);half(i+1,end,m|(Mask{1}<<(k[i]-1)),ar+k[i]*(k[i]+1),first,shard,mod);
 }
 void run(int sh,int mod){int mid=k.size()/2;half(0,mid,0,0,true,sh,mod);half(mid,k.size(),0,0,false,sh,mod);}
};
int main(int argc,char**argv){if(argc!=7)return 2;OblongSplit s(std::stoull(argv[1],nullptr,16),std::stoi(argv[2]),std::stoi(argv[3]),std::stoll(argv[4]));s.run(std::stoi(argv[5]),std::stoi(argv[6]));std::cout<<"summary "<<s.allocations<<" "<<s.balance<<" "<<s.corners<<" "<<s.events<<" "<<s.partial<<" "<<s.first_ok<<" "<<s.both<<std::endl;}
