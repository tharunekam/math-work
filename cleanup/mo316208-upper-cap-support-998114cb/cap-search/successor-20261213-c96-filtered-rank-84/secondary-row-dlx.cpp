// Directed chain components are paths. With single-use endpoint slots, adding an
// edge within a connected component is exactly the operation closing a cycle.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <map>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <unordered_set>
#include <vector>

using Clock = std::chrono::steady_clock;
struct Row {
    std::vector<int> columns;
    std::vector<std::pair<int,int>> edges;
    int half=-1, tag=-1;
};

class Forest {
    struct Change { int winner, loser, old_size; };
    std::vector<int> parent, size;
    std::vector<Change> history;
    int root(int x) const {
        while (parent[x] != x) x=parent[x];
        return x;
    }
public:
    explicit Forest(int n) : parent(n), size(n,1) {std::iota(parent.begin(),parent.end(),0);}
    size_t checkpoint() const {return history.size();}
    void append_partition(std::string& out) const {
        std::vector<int> canon(parent.size(),-1);
        for(int i=0;i<static_cast<int>(parent.size());++i) {
            int r=root(i);
            if(canon[r]<0) canon[r]=i;
            int label=canon[r];
            out.append(reinterpret_cast<const char*>(&label),sizeof(label));
        }
    }
    bool join(int x,int y) {
        x=root(x); y=root(y);
        if (x==y) return false;
        if (size[x]<size[y]) std::swap(x,y);
        history.push_back({x,y,size[x]});
        parent[y]=x; size[x]+=size[y];
        return true;
    }
    void rollback(size_t n) {
        while (history.size()>n) {
            auto h=history.back(); history.pop_back();
            parent[h.loser]=h.loser; size[h.winner]=h.old_size;
        }
    }
};

class Search {
    struct Node {int l,r,u,d,col,row;};
    std::vector<Node> a;
    std::vector<int> count, chosen, row_anchor;
    const std::vector<Row>& rows;
    Forest forest;
    const uint64_t limit;
    const double seconds;
    Clock::time_point started;
    bool found=false, stopped=false;
    uint64_t nodes=0, cycle_rejects=0, trials=0;
    size_t max_depth=0;
    bool prefer_long=false, scarcity_priority=false, hall_priority=false, support_priority=false, reserve_priority=false, degree_hall_priority=false;
    bool rank_priority=false,rank_enabled=false,local_rank_priority=false,tight_rank_priority=false,slack_rank_priority=false,filtered_rank_priority=false;
    uint64_t filtered_union_rows_skipped=0;
    uint64_t slack_rank_checks=0,slack_rank_removed=0,slack_rank_positive_removed=0,slack_rank_prunes=0,slack_rank_min_lifts=0;
    uint64_t tight_rank_checks=0,tight_rank_removed=0,tight_rank_prunes=0;
    uint64_t local_rank_calls=0,local_rank_prunes=0,local_rank_scans=0;
    int degree_primary=0;
    uint64_t rank_calls=0,rank_prunes=0,rank_aborts=0,rank_scans=0;
    uint64_t chosen_edges=0,max_physical_edges=0,tag_best_edges=0,ordered_branch_nodes=0;
    int tags[2]={-1,-1};
    std::vector<int> tag_values, row_tag, half_counts, tagged_counts;
    int tag_stride=0;
    // A forced tag represents one disjoint root partition, not a chosen row.
    int forced_tag=-1;
    uint64_t tag_slice_limit=0;
    bool tag_slice_hit=false;
    struct TagTrial {int tag; uint64_t nodes; int outcome; uint64_t best_edges;};
    std::vector<TagTrial> tag_trials;
    uint64_t root_pair_checks=0,root_pair_domains=0,root_compatible_pairs=0,root_pair_empty_tags=0;
    uint64_t root_pair_unsupported_rows=0,root_pair_applied=0,root_pair_restored=0;
    int half_anchor[2]={0,0}, common_tags=0, initial_common_tags=0, original_primary=0;
    uint64_t midpoint_zero_prunes=0, midpoint_hidden_rows=0, midpoint_scans=0, promoted_branch_nodes=0;
    std::vector<unsigned char> covered;
    std::unordered_set<std::string> failed;
    uint64_t memo_hits=0, memo_inserts=0, cycle_lookahead_rows=0, cycle_zero_prunes=0;
    std::string state_key() const {
        std::string k(reinterpret_cast<const char*>(covered.data()),covered.size());
        k.append(reinterpret_cast<const char*>(tags),sizeof(tags));
        k.append(reinterpret_cast<const char*>(&forced_tag),sizeof(forced_tag));
        forest.append_partition(k);
        return k;
    }
    void remember(const std::string& k) {
        if(!k.empty() && !stopped && !found && failed.size()<150000)
            if(failed.insert(k).second) ++memo_inserts;
    }
    bool viable(int id) {
        if(!tag_ok(id)) return false;
        ++cycle_lookahead_rows;
        auto mark=forest.checkpoint();
        bool ok=true;
        for(auto [u,v]:rows[id].edges) if(!forest.join(u,v)) {ok=false; break;}
        forest.rollback(mark);
        return ok;
    }
    int cycle_count(int c) {
        int n=0;
        for(int j=a[c].d;j!=c;j=a[j].d) if(viable(a[j].row)) ++n;
        return n;
    }
    // Necessary compatibility between two rows in a completion. A row can
    // cover both queried columns itself; distinct rows must be disjoint,
    // midpoint-compatible, and acyclic together with the current forest.
    uint64_t pair_checks=0,pair_removed=0,pair_zero_prunes=0,pair_calls=0;
    bool pair_ok(int x,int y) {
        ++pair_checks;
        if(x==y) return true;
        const Row &r=rows[x],&s=rows[y];
        if(r.half>=0 && s.half>=0 &&
            (r.half==s.half || r.tag!=s.tag)) return false;
        for(int c:r.columns)
            if(std::find(s.columns.begin(),s.columns.end(),c)!=s.columns.end()) return false;
        auto mark=forest.checkpoint();
        bool ok=true;
        for(auto [u,v]:r.edges) if(!forest.join(u,v)) {ok=false;break;}
        if(ok) for(auto [u,v]:s.edges) if(!forest.join(u,v)) {ok=false;break;}
        forest.rollback(mark);
        return ok;
    }
    // Restricted arc consistency on at most four small uncovered primary
    // domains. All retained rows are initially live and individually viable.
    // Deletions are local to this search node and never mutate dancing links.
    uint64_t intersection_hits=0, joint_implication_hits=0;
    uint64_t promoted_columns=0, demoted_columns=0, closure_rounds=0, closure_zero_prunes=0;
    // In the current subtree a proven compulsory secondary column is an
    // ordinary primary exact-one obligation. Insert it into the header ring.
    // Demote in reverse order only after uncovering all descendant choices.
    bool promote(int h) {
        if(covered[h]) throw std::runtime_error("promoting covered column");
        if(a[h].l!=h || a[h].r!=h) return false;
        int p=a[0].l;
        a[h].l=p; a[h].r=0; a[p].r=h; a[0].l=h;
        ++promoted_columns;
        return true;
    }
    void demote(int h) {
        if(covered[h] || a[h].l==h || a[h].r==h)
            throw std::runtime_error("bad mandatory-column rollback");
        a[a[h].l].r=a[h].r; a[a[h].r].l=a[h].l;
        a[h].l=a[h].r=h;
        ++demoted_columns;
    }
    bool pair_filter(int &c,std::vector<int>& eligible,std::vector<int>& discarded,std::vector<int>& required) {
        if(count[c]>16) return true;
        ++pair_calls;
        std::vector<int> cols;
        for(int j=a[0].r;j;j=a[j].r)
            if(j!=c && count[j]<=16) cols.push_back(j);
        std::sort(cols.begin(),cols.end(),[&](int x,int y){
            return count[x]!=count[y]?count[x]<count[y]:x<y;
        });
        if(cols.size()>3) cols.resize(3);
        cols.insert(cols.begin(),c);
        std::vector<std::vector<int>> domains(cols.size());
        for(size_t k=0;k<cols.size();++k) {
            int d=cols[k];
            for(int j=a[d].d;j!=d;j=a[j].d)
                if(viable(a[j].row)) domains[k].push_back(a[j].row);
            if(domains[k].empty()) {++pair_zero_prunes;return false;}
        }
        const auto original=domains;
        bool changed=true;
        while(changed) {
            changed=false;
            for(size_t k=0;k<domains.size();++k)
                for(size_t l=0;l<domains.size();++l) if(k!=l) {
                    auto &d=domains[k];const auto &other=domains[l];
                    size_t old=d.size();
                    d.erase(std::remove_if(d.begin(),d.end(),[&](int x){
                        return std::none_of(other.begin(),other.end(),
                                            [&](int y){return pair_ok(x,y);});
                    }),d.end());
                    pair_removed+=old-d.size();
                    if(d.empty()) {++pair_zero_prunes;return false;}
                    changed=changed||d.size()!=old;
                }
        }
        std::vector<int> forced;
        if(!joint_filter(domains,cols,forced)) return false;
        // Each complete local tuple occupies every forced column. A row
        // outside all queried domains cannot occupy one of these columns:
        // it would conflict with a row of every possible supporting tuple.
        for(int d:forced) {
            int h=d+1;
            if(count[h]>256) continue;
            required.push_back(h);
            for(int j=a[h].d;j!=h;j=a[j].d) {
                int id=a[j].row; const auto& cs=rows[id].columns;
                if(std::none_of(cols.begin(),cols.end(),[&](int p){
                    return std::find(cs.begin(),cs.end(),p-1)!=cs.end();
                })) {discarded.push_back(id); ++joint_implication_hits;}
            }
        }
        for(size_t k=0;k<domains.size();++k)
            for(int id:original[k])
                if(std::find(domains[k].begin(),domains[k].end(),id)==domains[k].end())
                    discarded.push_back(id);
        // Every completion chooses one surviving row for each mandatory domain.
        // If every survivor covers d, a row covering d without covering that
        // mandatory column cannot coexist with any completion. This holds for
        // both primary and secondary d. Only scan bounded raw columns; skip
        // larger columns without drawing a conclusion.
        for(size_t k=0;k<domains.size();++k) {
            std::vector<int> shared=rows[domains[k][0]].columns;
            for(int id:domains[k]) {
                const auto& cs=rows[id].columns;
                shared.erase(std::remove_if(shared.begin(),shared.end(),[&](int d){
                    return std::find(cs.begin(),cs.end(),d)==cs.end();
                }),shared.end());
            }
            for(int d:shared) {
                int h=d+1;
                if(h==cols[k] || count[h]>256) continue;
                required.push_back(h);
                for(int j=a[h].d;j!=h;j=a[j].d) {
                    int id=a[j].row; const auto& cs=rows[id].columns;
                    if(std::find(cs.begin(),cs.end(),cols[k]-1)==cs.end()) {
                        discarded.push_back(id); ++intersection_hits;
                    }
                }
            }
        }
        std::sort(discarded.begin(),discarded.end());
        discarded.erase(std::unique(discarded.begin(),discarded.end()),discarded.end());
        size_t k=0;
        for(size_t l=1;l<domains.size();++l)
            if(domains[l].size()<domains[k].size()) k=l;
        c=cols[k];eligible=std::move(domains[k]);
        std::sort(eligible.begin(),eligible.end());
        return true;
    }
    // A completion has a simultaneous supporting tuple for every selected domain.
    // Enumerate local tuples with distinct rows covering disjoint columns, consistent
    // half tags, and acyclic union in the current forest. A row may witness multiple
    // domains but its physical edges are joined only once. On budget abort, retain
    // the entire pair-filtered domain set: incomplete enumeration never prunes.
    uint64_t joint_calls=0,joint_nodes=0,joint_removed=0,joint_zero_prunes=0,joint_budget=0;
    bool joint_filter(std::vector<std::vector<int>>& domains,const std::vector<int>& cols,std::vector<int>& forced) {
        if(domains.size()<3 || std::any_of(domains.begin(),domains.end(),
               [](const auto& d){return d.size()>8;})) return true;
        ++joint_calls;
        std::vector<std::vector<unsigned char>> support;
        size_t pending=0;
        for(const auto& d:domains) {support.emplace_back(d.size(),0); pending+=d.size();}
        std::vector<size_t> pick(domains.size(),0);
        std::vector<int> distinct;
        uint64_t local=0;
        bool interrupted=false, first_tuple=true;
        auto rec=[&](auto&& self,size_t k)->void {
            if((!pending && !first_tuple && forced.empty()) || interrupted) return;
            if(++local>512) {interrupted=true; return;}
            if(k==domains.size()) {
                // Intersect the unions of occupied non-domain columns of
                // every fully compatible local tuple. The query columns
                // themselves are trivially occupied and need not be stored.
                if(first_tuple || !forced.empty()) {
                    std::vector<int> occupied;
                    for(int id:distinct) for(int d:rows[id].columns)
                        if(std::find(cols.begin(),cols.end(),d+1)==cols.end())
                            occupied.push_back(d);
                    std::sort(occupied.begin(),occupied.end());
                    occupied.erase(std::unique(occupied.begin(),occupied.end()),occupied.end());
                    if(first_tuple) {forced=std::move(occupied); first_tuple=false;}
                    else forced.erase(std::remove_if(forced.begin(),forced.end(),[&](int d){
                        return !std::binary_search(occupied.begin(),occupied.end(),d);
                    }),forced.end());
                }
                for(size_t i=0;i<pick.size();++i)
                    if(!support[i][pick[i]]) {support[i][pick[i]]=1; --pending;}
                return;
            }
            for(size_t j=0;j<domains[k].size();++j) {
                int id=domains[k][j]; const Row& r=rows[id];
                pick[k]=j;
                if(std::find(distinct.begin(),distinct.end(),id)!=distinct.end()) {
                    self(self,k+1);
                } else {
                    bool ok=true;
                    for(int old:distinct) {
                        const Row& q=rows[old];
                        if(r.half>=0 && q.half>=0 && (r.half==q.half || r.tag!=q.tag)) {ok=false;break;}
                        for(int c:r.columns)
                            if(std::find(q.columns.begin(),q.columns.end(),c)!=q.columns.end()) {ok=false;break;}
                        if(!ok) break;
                    }
                    if(!ok) continue;
                    auto mark=forest.checkpoint();
                    for(auto [u,v]:r.edges) if(!forest.join(u,v)) {ok=false;break;}
                    if(ok) {distinct.push_back(id); self(self,k+1); distinct.pop_back();}
                    forest.rollback(mark);
                }
                if((!pending && !first_tuple && forced.empty()) || interrupted) break;
            }
        };
        auto original=forest.checkpoint();
        rec(rec,0);
        if(forest.checkpoint()!=original) throw std::runtime_error("joint rollback mismatch");
        joint_nodes+=local;
        if(interrupted) {forced.clear();++joint_budget;return true;}
        if(!pending) return true;
        for(size_t i=0;i<domains.size();++i) {
            auto& d=domains[i]; size_t out=0;
            for(size_t j=0;j<d.size();++j) if(support[i][j]) d[out++]=d[j];
            joint_removed+=d.size()-out;d.resize(out);
            if(d.empty()) {++joint_zero_prunes;return false;}
        }
        return true;
    }
    uint64_t filtered_column_evaluations=0, tag_zero_prunes=0;
    size_t bucket(int c,int h) const {return 2*static_cast<size_t>(c)+h;}
    void adjust(int j,int delta) {
        int c=a[j].col, id=a[j].row;
        count[c]+=delta;
        int h=rows[id].half;
        if(h>=0) {
            size_t b=bucket(c,h);
            half_counts[b]+=delta;
            size_t ix=b*tag_stride+row_tag[id];
            int old=tagged_counts[ix], next=old+delta;
            if(half_anchor[h]==c && half_anchor[1-h] && ((old>0)!=(next>0))) {
                size_t other=bucket(half_anchor[1-h],1-h)*tag_stride+row_tag[id];
                if(tagged_counts[other]>0) common_tags+=(next>0?1:-1);
            }
            tagged_counts[ix]=next;
        }
    }
    bool tag_ok(int id) const {
        int h=rows[id].half;
        return h<0 || (tags[h]<0 && (forced_tag<0 || forced_tag==row_tag[id]) && (tags[1-h]<0 || tags[1-h]==row_tag[id]));
    }
    int effective(int c) {
        int n=count[c];
        if(forced_tag>=0 || tags[0]>=0 || tags[1]>=0) {
            ++filtered_column_evaluations;
            for(int h=0;h<2;++h) {
                size_t b=bucket(c,h);
                if(tags[h]>=0) n-=half_counts[b];
                else if(tags[1-h]>=0 || forced_tag>=0) n+=tagged_counts[b*tag_stride+(tags[1-h]>=0?tags[1-h]:forced_tag)]-half_counts[b];
            }
        }
        if(n<0 || n>count[c]) throw std::runtime_error("invalid filtered cardinality");
        if(rows.size()<100) {
            int scan=0,total=0;
            for(int j=a[c].d;j!=c;j=a[j].d) {++total; if(tag_ok(a[j].row)) ++scan;}
            if(total!=count[c] || scan!=n) throw std::runtime_error("tag cardinality replay mismatch");
        }
        return n;
    }
    // A row live in an uncovered primary column has every node live.
    // Remove every node and undo in reverse order after descendant covers.
    uint64_t inherited_removed=0,inherited_restored=0;
    void hide_row(int id) {
        int first=row_anchor.at(id),j=first;
        if(first<0) throw std::runtime_error("missing row anchor");
        do {
            if(covered[a[j].col] || a[a[j].u].d!=j || a[a[j].d].u!=j)
                throw std::runtime_error("attempted to hide non-live row");
            a[a[j].u].d=a[j].d; a[a[j].d].u=a[j].u; adjust(j,-1);
            j=a[j].r;
        } while(j!=first);
        ++inherited_removed;
    }
    void restore_row(int id) {
        int first=row_anchor.at(id),j=a[first].l;
        for(;;) {
            if(covered[a[j].col] || a[a[j].u].d!=a[j].d || a[a[j].d].u!=a[j].u)
                throw std::runtime_error("invalid inherited-row rollback");
            adjust(j,1); a[a[j].u].d=j; a[a[j].d].u=j;
            if(j==first) break;
            j=a[j].l;
        }
        ++inherited_restored;
    }
    // Both anchors are original mandatory columns whose live rows all
    // belong to their respective half. Thus every completion must choose
    // one row from each anchor, with a shared midpoint tag.
    bool prune_midpoint(std::vector<int>& hidden) {
        if(!half_anchor[0] || !half_anchor[1] || tags[0]>=0 || tags[1]>=0 ||
           covered[half_anchor[0]] || covered[half_anchor[1]]) return true;
        if(rows.size()<100) {
            int exact=0;
            for(int t=0;t<tag_stride;++t)
                if(tagged_counts[bucket(half_anchor[0],0)*tag_stride+t]>0 &&
                   tagged_counts[bucket(half_anchor[1],1)*tag_stride+t]>0) ++exact;
            if(exact!=common_tags) throw std::runtime_error("midpoint support rollback mismatch");
        }
        if(forced_tag>=0) {
            for(int h=0;h<2;++h) if(!tagged_counts[bucket(half_anchor[h],h)*tag_stride+forced_tag]) {++midpoint_zero_prunes;return false;}
            return true;
        }
        if(!common_tags) {++midpoint_zero_prunes;return false;}
        for(int h=0;h<2;++h) {
            int c=half_anchor[h];
            if(count[c]>128) continue;
            std::vector<int> drop;
            for(int j=a[c].d;j!=c;j=a[j].d) {
                int id=a[j].row;
                ++midpoint_scans;
                if(rows[id].half!=h) throw std::runtime_error("nonexclusive midpoint anchor");
                if(!tagged_counts[bucket(half_anchor[1-h],1-h)*tag_stride+row_tag[id]]) drop.push_back(id);
            }
            for(int id:drop) {hide_row(id);hidden.push_back(id);++midpoint_hidden_rows;}
        }
        return true;
    }
    void cover(int c) {
        if(covered[c]) throw std::runtime_error("double cover");
        covered[c]=1;
        a[a[c].l].r=a[c].r; a[a[c].r].l=a[c].l;
        for(int i=a[c].d;i!=c;i=a[i].d)
            for(int j=a[i].r;j!=i;j=a[j].r) {
                a[a[j].u].d=a[j].d; a[a[j].d].u=a[j].u; adjust(j,-1);
            }
    }
    void uncover(int c) {
        for(int i=a[c].u;i!=c;i=a[i].u)
            for(int j=a[i].l;j!=i;j=a[j].l) {
                adjust(j,1); a[a[j].u].d=j; a[a[j].d].u=j;
            }
        a[a[c].l].r=c; a[a[c].r].l=c;
        if(!covered[c]) throw std::runtime_error("double uncover");
        covered[c]=0;
    }
    double elapsed() const {return std::chrono::duration<double>(Clock::now()-started).count();}
    // For pairwise row-disjoint mandatory domains every completion needs
    // distinct rows. Each chosen row owns its last column (a pole token
    // in the physical catalogue), and no two selected rows may share it.
    // Matching these tokens is a necessary relaxation, not a sufficiency test.
    uint64_t pole_hall_calls=0,pole_hall_prunes=0,pole_hall_groups=0;
    uint64_t matching_forced=0,matching_removed=0,matching_replays=0,reservation_scans=0,reservation_removed=0;
    uint64_t degree_hall_calls=0,degree_hall_prunes=0,degree_hall_removed=0,degree_hall_forced=0,degree_hall_reserved=0,degree_hall_replays=0;
    // Select a second exclusive token from each row, excluding its mandatory
    // anchor and its existing last-column pole token. Skip domains with any
    // row lacking such a token. A completion selects distinct rows, and all
    // columns are exclusive: the representatives therefore form an injection.
    // Choosing the least populated column is a deterministic heuristic only.
    bool degree_hall(const std::vector<int>& anchors,std::vector<int>& required,std::vector<int>& removed) {
        std::vector<int> cs;
        std::vector<std::vector<int>> ds;
        auto project=[&](int id,int c) {
            const auto& rc=rows[id].columns;
            int best=-1;
            for(int t:rc) if(t!=c-1 && t!=rc.back()) {
                if(best<0 || count[t+1]<count[best+1] || (count[t+1]==count[best+1] && t<best)) best=t;
            }
            return best;
        };
        for(int c:anchors) {
            std::vector<int> ts;
            bool missing=false;
            for(int j=a[c].d;j!=c;j=a[j].d) {
                int id=a[j].row;
                if(!tag_ok(id)) continue;
                int t=project(id,c);
                if(t<0) {missing=true;break;}
                ts.push_back(t);
            }
            if(missing || ts.empty()) continue;
            std::sort(ts.begin(),ts.end());
            ts.erase(std::unique(ts.begin(),ts.end()),ts.end());
            cs.push_back(c);ds.push_back(std::move(ts));
        }
        int n=static_cast<int>(ds.size());
        if(n<3) return true;
        ++degree_hall_calls;
        std::vector<int> match(count.size(),-1),seen(count.size(),0);
        int stamp=0;
        auto augment=[&](auto&& self,int i)->bool {
            for(int t:ds[i]) {
                if(seen[t]==stamp) continue;
                seen[t]=stamp;
                if(match[t]<0 || self(self,match[t])) {match[t]=i;return true;}
            }
            return false;
        };
        for(int i=0;i<n;++i) {
            ++stamp;
            if(!augment(augment,i)) {++degree_hall_prunes;return false;}
        }
        std::vector<uint32_t> reach(n,0);
        std::vector<char> freepath(n,0);
        std::vector<int> owner(n,-1);
        for(int i=0;i<n;++i) for(int t:ds[i]) {
            int j=match[t];
            if(j<0) freepath[i]=1;
            else {
                reach[i]|=uint32_t(1)<<j;
                if(j==i) owner[i]=t;
            }
        }
        for(int j=0;j<n;++j) for(int i=0;i<n;++i)
            if(reach[i]&(uint32_t(1)<<j)) {reach[i]|=reach[j];freepath[i]|=freepath[j];}
        auto supported=[&](int i,int t) {
            int j=match[t];
            return j<0 || freepath[j] || (reach[j]&(uint32_t(1)<<i));
        };
        // Independent tiny matching oracle, not a physical-cover assumption.
        if(rows.size()<100 && n<=6) {
            std::vector<int> choice(n,-1),used(count.size(),0),mandatory(count.size(),1);
            std::vector<std::set<int>> allowed(n);
            uint64_t solutions=0;
            auto enumerate=[&](auto&& self,int i)->void {
                if(i==n) {
                    ++solutions;
                    for(int k=0;k<n;++k) allowed[k].insert(choice[k]);
                    for(size_t t=0;t<used.size();++t) if(!used[t]) mandatory[t]=0;
                    return;
                }
                for(int t:ds[i]) if(!used[t]) {
                    choice[i]=t;used[t]=1;self(self,i+1);used[t]=0;
                }
            };
            enumerate(enumerate,0);
            if(!solutions) throw std::runtime_error("degree matching replay missing");
            for(int i=0;i<n;++i) {
                if(owner[i]<0 || bool(mandatory[owner[i]])==bool(freepath[i]))
                    throw std::runtime_error("degree mandatory token mismatch");
                for(int t:ds[i]) if(bool(allowed[i].count(t))!=supported(i,t))
                    throw std::runtime_error("degree matching edge mismatch");
            }
            ++degree_hall_replays;
        }
        for(int i=0;i<n;++i) {
            if(owner[i]<0) throw std::runtime_error("unmatched degree projection");
            int c=cs[i];
            for(int j=a[c].d;j!=c;j=a[j].d) {
                int id=a[j].row;
                if(tag_ok(id) && !supported(i,project(id,c))) {
                    removed.push_back(id);++degree_hall_removed;
                }
            }
        }
        int remaining=256;
        for(int i=0;i<n;++i) if(!freepath[i]) {
            int t=owner[i],h=t+1;
            required.push_back(h);++degree_hall_forced;
            if(count[h]>128 || count[h]>remaining) continue;
            remaining-=count[h];
            for(int j=a[h].d;j!=h;j=a[j].d) {
                int id=a[j].row;
                if(!tag_ok(id)) continue;
                // A compulsory representative must be occupied by the
                // selected row projecting to it, not merely by a row
                // which contains it as an unprojected extra column.
                bool valid=false;
                const auto& rc=rows[id].columns;
                for(int k=0;k<n;++k) if(std::find(rc.begin(),rc.end(),cs[k]-1)!=rc.end()) {
                    if(project(id,cs[k])==t && supported(k,t)) valid=true;
                    break;
                }
                if(!valid) {removed.push_back(id);++degree_hall_reserved;}
            }
        }
        return true;
    }
    bool pole_hall(std::vector<int>& required,std::vector<int>& removed) {
        std::vector<int> cols,chosen_cols;
        for(int c=a[0].r;c;c=a[c].r) if(count[c]<=16) cols.push_back(c);
        if(cols.size()<3) return true;
        std::stable_sort(cols.begin(),cols.end(),[&](int x,int y){return count[x]<count[y];});
        std::vector<std::vector<int>> domains;
        for(int c:cols) {
            std::vector<int> tokens;
            bool overlap=false;
            for(int j=a[c].d;j!=c;j=a[j].d) {
                int id=a[j].row;
                if(!tag_ok(id)) continue;
                const auto& rc=rows[id].columns;
                for(int old:chosen_cols)
                    if(std::find(rc.begin(),rc.end(),old-1)!=rc.end()) {overlap=true;break;}
                if(overlap) break;
                tokens.push_back(rc.back());
            }
            if(overlap) continue;
            if(tokens.empty()) {++pole_hall_calls;++pole_hall_prunes;return false;}
            std::sort(tokens.begin(),tokens.end());
            tokens.erase(std::unique(tokens.begin(),tokens.end()),tokens.end());
            chosen_cols.push_back(c);domains.push_back(std::move(tokens));
            if(domains.size()==16) break;
        }
        // The selected mandatory domains have pairwise disjoint live row sets.
        // Every completion must choose a distinct row from each domain. For
        // each prefix of these domains, the sum of their minimum edge counts
        // lower-bounds the number of selected forest edges in that prefix.
        // The contracted union graphic rank is an upper bound. A deficient
        // prefix is impossible even if the global remaining graph has rank.
        if(local_rank_priority && (rows.size()<100 || chosen_edges>=16)) {
            ++local_rank_calls;
            auto mark=forest.checkpoint();
            size_t needed=0,rank=0;
            for(int c:chosen_cols) {
                // If previous disjoint domains require as many edges as their
                // union rank, every completion spans exactly the same partition.
                // Test each row of the next disjoint domain after contraction.
                // Rejected rows cannot occur in any forest completion. Preserve
                // the original relaxed union and defer deletions to the caller.
                // A prefix needs at least "needed" edges, but its relaxed
                // union has rank "rank". With a proposed row R, a forest
                // can use at most rank + gain(R) edges in that union.
                // Thus loss(R) = |R|-gain(R) cannot exceed rank-needed.
                // This extends tight-prefix support to positive rank slack.
                // Keep the relaxed union and lift minima only on supported
                // rows; deferred deletions retain reversible search state.
                // A rejected row has no forest completion, so its edges need not enter
                // the relaxed union for any subsequent prefix. Record the domain-local
                // removal interval; do not change the DLX structure during this scan.
                size_t domain_removed_start=removed.size();
                size_t support_minimum=static_cast<size_t>(-1);
                if(slack_rank_priority && needed>0 && rank>=needed && rank-needed<=2) {
                    ++slack_rank_checks;
                    auto slack_mark=forest.checkpoint();
                    size_t slack=rank-needed;
                    for(int j=a[c].d;j!=c;j=a[j].d) {
                        int id=a[j].row;
                        if(!tag_ok(id)) continue;
                        size_t loss=0;
                        for(auto [u,v]:rows[id].edges) if(!forest.join(u,v)) ++loss;
                        forest.rollback(slack_mark);
                        if(loss>slack) {
                            removed.push_back(id);++slack_rank_removed;
                            if(slack) ++slack_rank_positive_removed;
                        } else support_minimum=std::min(support_minimum,rows[id].edges.size());
                    }
                    if(support_minimum==static_cast<size_t>(-1)) {forest.rollback(mark);++slack_rank_prunes;return false;}
                } else if(tight_rank_priority && needed>0 && rank==needed) {
                    ++tight_rank_checks;
                    bool supported=false;
                    auto tight_mark=forest.checkpoint();
                    for(int j=a[c].d;j!=c;j=a[j].d) {
                        int id=a[j].row;
                        if(!tag_ok(id)) continue;
                        bool ok=true;
                        for(auto [u,v]:rows[id].edges) if(!forest.join(u,v)) {ok=false;break;}
                        forest.rollback(tight_mark);
                        if(ok) supported=true;
                        else {removed.push_back(id);++tight_rank_removed;}
                    }
                    if(!supported) {forest.rollback(mark);++tight_rank_prunes;return false;}
                }
                size_t minimum=static_cast<size_t>(-1);
                for(int j=a[c].d;j!=c;j=a[j].d) {
                    int id=a[j].row;
                    if(!tag_ok(id)) continue;
                    ++local_rank_scans;
                    minimum=std::min(minimum,rows[id].edges.size());
                    if(filtered_rank_priority && std::find(removed.begin()+domain_removed_start,removed.end(),id)!=removed.end()) {++filtered_union_rows_skipped;continue;}
                    for(auto [u,v]:rows[id].edges) if(forest.join(u,v)) ++rank;
                }
                if(minimum==static_cast<size_t>(-1)) {
                    forest.rollback(mark); ++local_rank_prunes; return false;
                }
                if(support_minimum!=static_cast<size_t>(-1) && support_minimum>minimum) {minimum=support_minimum;++slack_rank_min_lifts;}
                needed+=minimum;
                if(rank<needed) {
                    forest.rollback(mark); ++local_rank_prunes; return false;
                }
            }
            forest.rollback(mark);
        }
        if(domains.size()<3) return true;
        ++pole_hall_calls;pole_hall_groups+=domains.size();
        std::vector<int> match(count.size(),-1),seen(count.size(),0);
        int stamp=0;
        auto augment=[&](auto&& self,int i)->bool {
            for(int t:domains[i]) {
                if(seen[t]==stamp) continue;
                seen[t]=stamp;
                if(match[t]<0 || self(self,match[t])) {match[t]=i;return true;}
            }
            return false;
        };
        for(int i=0;i<static_cast<int>(domains.size());++i) {
            ++stamp;
            if(!augment(augment,i)) {++pole_hall_prunes;return false;}
        }
        if(!support_priority) return true;
        // Domain i owns its matched token. An arc i -> j means i could
        // instead take j's token; a free token terminates an alternating path.
        // A matched token is compulsory iff its owner cannot reach a free token.
        // An edge i -> j is supported iff it closes an alternating cycle or
        // can reach a free token from j. This is the complete matching
        // relaxation, not a sufficient physical-cover test.
        int n=static_cast<int>(domains.size());
        std::vector<uint32_t> reach(n,0);
        std::vector<char> freepath(n,0);
        std::vector<int> owner(n,-1);
        for(int i=0;i<n;++i) for(int t:domains[i]) {
            int j=match[t];
            if(j<0) freepath[i]=1;
            else {
                reach[i]|=uint32_t(1)<<j;
                if(j==i) owner[i]=t;
            }
        }
        for(int j=0;j<n;++j) for(int i=0;i<n;++i)
            if(reach[i]&(uint32_t(1)<<j)) {reach[i]|=reach[j];freepath[i]|=freepath[j];}
        auto supported=[&](int i,int t) {
            int j=match[t];
            return j<0 || freepath[j] || (reach[j]&(uint32_t(1)<<i));
        };
        // For small controls independently enumerate all injective assignments
        // and compare every edge and every compulsory token.
        if(rows.size()<100 && n<=6) {
            std::vector<int> choice(n,-1),used(count.size(),0),mandatory(count.size(),1);
            std::vector<std::set<int>> allowed(n);
            uint64_t solutions=0;
            auto enumerate=[&](auto&& self,int i)->void {
                if(i==n) {
                    ++solutions;
                    for(int k=0;k<n;++k) allowed[k].insert(choice[k]);
                    for(size_t t=0;t<used.size();++t) if(!used[t]) mandatory[t]=0;
                    return;
                }
                for(int t:domains[i]) if(!used[t]) {
                    choice[i]=t;used[t]=1;self(self,i+1);used[t]=0;
                }
            };
            enumerate(enumerate,0);
            if(!solutions) throw std::runtime_error("matching support replay has no matching");
            for(int i=0;i<n;++i) {
                if(owner[i]<0 || bool(mandatory[owner[i]])==bool(freepath[i]))
                    throw std::runtime_error("mandatory matching token replay mismatch");
                for(int t:domains[i]) if(bool(allowed[i].count(t))!=supported(i,t))
                    throw std::runtime_error("matching edge support replay mismatch");
            }
            ++matching_replays;
        }
        for(int i=0;i<n;++i) {
            if(owner[i]<0) throw std::runtime_error("unmatched Hall domain");
            if(!freepath[i]) {required.push_back(owner[i]+1);++matching_forced;}
            int c=chosen_cols[i];
            for(int j=a[c].d;j!=c;j=a[j].d) {
                int id=a[j].row;
                if(tag_ok(id) && !supported(i,rows[id].columns.back())) {
                    removed.push_back(id);++matching_removed;
                }
            }
        }
        // A compulsory token is occupied by a row selected from the
        // disjoint domains. Every live row outside their union which uses
        // that token conflicts with that mandatory selection. Reserve it
        // to the union, even if its column was already primary. Restrict
        // scanning for speed; omitting scans cannot remove a solution.
        if(reserve_priority) {
            int remaining=512;
            for(int i=0;i<n;++i) if(!freepath[i]) {
                int h=owner[i]+1;
                if(count[h]>256 || count[h]>remaining) continue;
                remaining-=count[h];
                for(int j=a[h].d;j!=h;j=a[j].d) {
                    int id=a[j].row;
                    if(!tag_ok(id)) continue;
                    ++reservation_scans;
                    const auto& rc=rows[id].columns;
                    bool inside=false;
                    for(int c:chosen_cols) if(std::find(rc.begin(),rc.end(),c-1)!=rc.end()) {inside=true;break;}
                    if(!inside) {removed.push_back(id);++reservation_removed;}
                }
            }
            std::sort(removed.begin(),removed.end());
            removed.erase(std::unique(removed.begin(),removed.end()),removed.end());
        }
        // Optional exact pruning only: the full-size search postpones costly
        // secondary projections until at least 24 physical edges are chosen.
        if(degree_hall_priority && (rows.size()<100 || chosen_edges>=24)) {
            if(!degree_hall(chosen_cols,required,removed)) return false;
            std::sort(removed.begin(),removed.end());
            removed.erase(std::unique(removed.begin(),removed.end()),removed.end());
        }
        return true;
    }
    // Every remaining row contributes two distinct degree slots per physical
    // edge (checked for the entire catalogue in the constructor). Any
    // completion therefore needs exactly uncovered_degree_slots/2 edges.
    // Their union with the current forest must be acyclic. The graphic
    // rank of the union of all live tag-compatible candidate edges after
    // contracting the current forest is an upper bound on that number.
    // Duplicate candidate edges are harmless; individually cyclic rows may
    // be retained in this relaxation. Only a complete insufficient-rank
    // scan prunes. Early saturation or scan-budget abort retains the node.
    bool residual_rank_ok() {
        ++rank_calls;
        std::vector<int> cols;
        for(int h=1;h<=degree_primary;++h) if(!covered[h]) cols.push_back(h);
        if(cols.size()%2) {++rank_prunes;return false;}
        size_t need=cols.size()/2,added=0;
        if(!need) return true;
        std::sort(cols.begin(),cols.end(),[&](int x,int y){return count[x]<count[y];});
        auto mark=forest.checkpoint();
        unsigned scans=0;
        for(int h:cols) for(int j=a[h].d;j!=h;j=a[j].d) {
            if(++scans>4096) {forest.rollback(mark);++rank_aborts;return true;}
            ++rank_scans;
            int id=a[j].row;
            if(!tag_ok(id)) continue;
            for(auto [u,v]:rows[id].edges) if(forest.join(u,v)) {
                if(++added>=need) {forest.rollback(mark);return true;}
            }
        }
        forest.rollback(mark);
        ++rank_prunes;return false;
    }
    void visit() {
        if ((limit && nodes>=limit) || elapsed()>=seconds) {stopped=true; return;}
        if(tag_slice_limit && nodes>=tag_slice_limit) {stopped=true;tag_slice_hit=true;return;}
        ++nodes; max_depth=std::max(max_depth,chosen.size());
        max_physical_edges=std::max(max_physical_edges,chosen_edges);
        tag_best_edges=std::max(tag_best_edges,chosen_edges);
        if (!a[0].r) {if ((tags[0]<0)!=(tags[1]<0)) return; found=true; return;}
        if(rank_enabled && rows.size()<100 && !residual_rank_ok()) return;
        std::string key;
        if(rows.size()<100) {
            key=state_key();
            if(failed.find(key)!=failed.end()) {++memo_hits; return;}
        }
        int c=0;
        std::vector<int> eligible,hidden,promoted,hall_required,hall_removed;
        if(hall_priority && !pole_hall(hall_required,hall_removed)) {remember(key);return;}
        auto rollback_local=[&]() {
            for(auto it=hidden.rbegin();it!=hidden.rend();++it) restore_row(*it);
            for(auto it=promoted.rbegin();it!=promoted.rend();++it) demote(*it);
        };
        for(int id:hall_removed) {hide_row(id);hidden.push_back(id);}
        for(int h:hall_required) if(promote(h)) promoted.push_back(h);
        // Each deletion/promotion follows from all completions of the current
        // state. Three rounds expose newly narrow mandatory columns without
        // unbounded work. Stopping the closure early simply loses deductions.
        for(int round=0;round<3;++round) {
            ++closure_rounds;
            if(!prune_midpoint(hidden)) {rollback_local();remember(key);return;}
            c=a[0].r; int best=effective(c);
            for(int j=a[c].r;j && best;j=a[j].r) {int k=effective(j); if(k<best) {c=j;best=k;}}
            if(!best) {
                if(count[c]) ++tag_zero_prunes;
                if(round) ++closure_zero_prunes;
                rollback_local();remember(key);return;
            }
            for(int j=a[0].r;j;j=a[j].r) {
                if(count[j]>8) continue;
                int k=cycle_count(j);
                if(!k) {
                    ++cycle_zero_prunes;if(round) ++closure_zero_prunes;
                    rollback_local();remember(key);return;
                }
                if(k<best) {c=j;best=k;}
            }
            std::vector<int> discarded,required;
            eligible.clear();
            if(!pair_filter(c,eligible,discarded,required)) {
                if(round) ++closure_zero_prunes;
                rollback_local();remember(key);return;
            }
            for(int id:discarded) {hide_row(id);hidden.push_back(id);}
            bool added=false;
            for(int h:required) if(promote(h)) {promoted.push_back(h);added=true;}
            if(discarded.empty() && !added) break;
        }
        // A just-promoted column may be the narrowest one after the final
        // round. Its live rows already inherit every proven local deletion.
        int best=effective(c);
        for(int j=a[0].r;j;j=a[j].r) {
            int k=effective(j);
            if(k<best) {c=j;best=k;eligible.clear();}
        }
        if(!best) {++closure_zero_prunes;rollback_local();remember(key);return;}
        if(rank_enabled && rows.size()>=100 && chosen_edges>=28 && !residual_rank_ok()) {rollback_local();remember(key);return;}
        if(c>original_primary) ++promoted_branch_nodes;
        // Value ordering only; all eligible live nodes remain admissible.
        const bool ordered_mode=prefer_long && best<=256;
        std::vector<int> ordered;
        if(ordered_mode) {
            for(int i=a[c].d;i!=c;i=a[i].d) {
                int id=a[i].row;
                if((eligible.empty() || std::binary_search(eligible.begin(),eligible.end(),id)) && tag_ok(id))
                    ordered.push_back(i);
            }
            // Integer scarcity score only changes the order of live candidates.
            // Each active mandatory slot is weighted by its current raw domain size.
            auto scarcity=[&](int i) {
                uint64_t w=0;
                for(int d:rows[a[i].row].columns) {
                    int h=d+1;
                    if(h!=c && !covered[h] && (a[h].l!=h || a[h].r!=h))
                        w+=65536ULL/(1+static_cast<uint64_t>(count[h]));
                }
                return w;
            };
            std::stable_sort(ordered.begin(),ordered.end(),[&](int x,int y) {
                if(scarcity_priority && best<=32) {
                    auto sx=scarcity(x),sy=scarcity(y);
                    if(sx!=sy) return sx>sy;
                }
                const Row &u=rows[a[x].row],&v=rows[a[y].row];
                if(u.edges.size()!=v.edges.size()) return u.edges.size()>v.edges.size();
                return u.columns.size()>v.columns.size();
            });
            ++ordered_branch_nodes;
        }
        cover(c);
        size_t cursor=0;
        for(int i=ordered_mode?(ordered.empty()?c:ordered[0]):a[c].d;i!=c;
            i=ordered_mode?(++cursor<ordered.size()?ordered[cursor]:c):a[i].d) {
            if ((++trials%128==0) && elapsed()>=seconds) {stopped=true; break;}
            auto checkpoint=forest.checkpoint();
            int id=a[i].row; const auto& row=rows[id]; int h=row.half;
            if(!eligible.empty() && !std::binary_search(eligible.begin(),eligible.end(),id)) continue;
            if(!tag_ok(id)) continue;
            bool ok=true;
            for(auto [u,v]:rows[id].edges) if (!forest.join(u,v)) {ok=false; break;}
            if(ok) {
                if(h>=0) tags[h]=row_tag[id];
                chosen.push_back(id);
                chosen_edges+=row.edges.size();
                for(int j=a[i].r;j!=i;j=a[j].r) cover(a[j].col);
                visit();
                if(found) return;
                for(int j=a[i].l;j!=i;j=a[j].l) uncover(a[j].col);
                chosen.pop_back();
                chosen_edges-=row.edges.size();
                if(h>=0) tags[h]=-1;
            } else ++cycle_rejects;
            forest.rollback(checkpoint);
            if(stopped) break;
        }
        uncover(c);
        rollback_local();
        remember(key);
    }
public:
    Search(int nprimary,int ncols,int ncomp,const std::vector<Row>& catalogue,uint64_t seed,
           uint64_t budget,double wall,int priority)
      : a(ncols+1), count(ncols+1), rows(catalogue), forest(ncomp), limit(budget), seconds(wall), prefer_long(priority!=0), scarcity_priority(priority>=2), hall_priority(priority>=3), support_priority(priority>=4), reserve_priority(priority>=5), degree_hall_priority(priority>=6), rank_priority(priority>=7), local_rank_priority(priority>=8), tight_rank_priority(priority>=9), slack_rank_priority(priority>=10), filtered_rank_priority(priority==11) {
        covered.assign(ncols+1,0);
        failed.reserve(150000);
        size_t total=ncols+1;
        for(const auto& row:rows) total+=row.columns.size();
        a.reserve(total);
        for(int c=0;c<=ncols;++c) a[c]={c,c,c,c,c,-1};
        for(int c=0;c<=nprimary;++c) { a[c].l=(c+nprimary)%(nprimary+1); a[c].r=(c+1)%(nprimary+1); }
        for(const auto& row:rows) if(row.half>=0) tag_values.push_back(row.tag);
        std::sort(tag_values.begin(),tag_values.end());
        tag_values.erase(std::unique(tag_values.begin(),tag_values.end()),tag_values.end());
        tag_stride=static_cast<int>(tag_values.size());
        row_tag.assign(rows.size(),-1);
        for(size_t id=0;id<rows.size();++id) if(rows[id].half>=0)
            row_tag[id]=static_cast<int>(std::lower_bound(tag_values.begin(),tag_values.end(),rows[id].tag)-tag_values.begin());
        half_counts.assign(2*static_cast<size_t>(ncols+1),0);
        tagged_counts.assign(half_counts.size()*tag_stride,0);
        std::vector<int> order(rows.size());
        std::iota(order.begin(),order.end(),0);
        if(seed) {std::mt19937_64 engine(seed);std::shuffle(order.begin(),order.end(),engine);}
        row_anchor.assign(rows.size(),-1);
        for(int id:order) {
            int first=-1, last=-1;
            for(int col:rows[id].columns) {
                int c=col+1,j=static_cast<int>(a.size()),u=a[c].u;
                a.push_back({j,j,u,c,c,id}); a[u].d=j; a[c].u=j; adjust(j,1);
                if(first<0) first=j;
                else {a[last].r=j; a[j].l=last; a[j].r=first; a[first].l=j;}
                last=j;
            }
            row_anchor[id]=first;
        }
        original_primary=nprimary;
        for(int h=0;h<2;++h)
            for(int c=1;c<=nprimary;++c)
                if(count[c]>0 && half_counts[bucket(c,h)]==count[c]) {half_anchor[h]=c;break;}
        if(half_anchor[0] && half_anchor[1])
            for(int t=0;t<tag_stride;++t)
                if(tagged_counts[bucket(half_anchor[0],0)*tag_stride+t]>0 &&
                   tagged_counts[bucket(half_anchor[1],1)*tag_stride+t]>0) ++common_tags;
        initial_common_tags=common_tags;
        // The only excluded original primary columns are the two exclusive
        // midpoint anchors when they occupy the final two slots. Verify the
        // exact cardinality invariant on every catalogue row before enabling.
        degree_primary=nprimary;
        if(half_anchor[0]==nprimary-1 && half_anchor[1]==nprimary) degree_primary-=2;
        rank_enabled=rank_priority && !local_rank_priority;
        for(const auto& row:rows) {
            size_t d=0;for(int c:row.columns) if(c<degree_primary) ++d;
            if(d!=2*row.edges.size()) {rank_enabled=false;break;}
        }
    }
    void run() {
        started=Clock::now();
        // The two exclusive original anchors force both halves to occur.
        // Hence the common midpoint tag partitions every complete cover once.
        // Without both anchors or with fewer than two common tags, use the
        // original search. Small fixtures use a one-node slice to test rollback.
        if(common_tags<2) visit();
        else {
            std::vector<int> schedule,deferred;
            auto product=[&](int t) {
                return static_cast<uint64_t>(tagged_counts[bucket(half_anchor[0],0)*tag_stride+t])*
                       static_cast<uint64_t>(tagged_counts[bucket(half_anchor[1],1)*tag_stride+t]);
            };
            for(int t=0;t<tag_stride;++t) if(product(t)>0) schedule.push_back(t);
            if(schedule.size()!=static_cast<size_t>(common_tags)) throw std::runtime_error("bad root tag partition");
            // Historical outcomes are search-order metadata only, never cuts.
            const std::set<int> attempted={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12304,12305,12306,12307,12308,12309,12310,12311,12312,12313,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12325,12326,12327,12328,12329,12331,12332,12333,12334,12335,12336,12337,12338,12339,12340,12341,12342,12343,12344,12346,12348,12349,12350,12351,12352,12353,12356,12357,12358,12359,12360,12361,12362,12363,12364,12366,12367,12368,12369,12370,12372,12373,12375,12376,12378,12379,12380,12381,12382,12383,12385,12387,12388,12389,12390,12391,12392,12393,12394,12395,12396,12398,12400,12401,12403,12404,12405,12406,12407,12408,12409,12412,12413,12414,12416,12417,12418,12420,12421,12423,12424,12425,12426,12427,12428,12430,12431,12432,12433,12435,12436,12437,12438,12439,12440,12441,12442,12443,12444,12446,12447,12450,12451,12453,12455,12457,12458,12459,12460,12461,12462,12465,12466,12467,12468,12469,12470,12472,12474,12475,12476,12478,12479,12480,12481,12483,12484,12485,12486,12487,12488,12489,12493,12495,12498,12499,12500,12502,12503,12504,12505,12506,12507,12508,12509,12512,12514,12516,12517,12519,12520,12521,12523,12524,12525,12526,12530,12531,12533,12534,12535,12536,12537,12538,12539,12541,12543,12544,12545,12548,12550,12552,12555,12556,12558,12562,12564,12568,12570,12571,12572,12573,12576,12577,12580,12582,12583,12584,12585,12586,12588,12590,12591,12592,12594,12595,12597,12598,12602,12605,12610,12612,12615,12616,12620,12624,12625,12630,12632,12634,12636,12638,12640,12642,12643,12644,12645,12650,12652,12657,12660,12663,12664,12666,12667,12670,12672,12678,12682,12684,12687,12690,12692,12693,12696,12700,12702,12703,12704,12706,12710,12712,12715,12716,12722,12730,12732,12736,12740,12742,12744,12750,12752,12754,12758,12762,12765,12772,12774,12780,12783,12784,12790,12792,12802,12804,12805,12810,12812,12817,12822,12823,12824,12826,12830,12832,12835,12844,12847,12850,12852,12855,12856,12860,12864,12870,12875,12876,12882,12892,12895,12904,12912,12918,12922,12925,12932,12952,12958,12967,12970,12972,12983,12984,12990,13010,13020,13023,13024,13030,13042,13047,13062,13063,13072,13092,13110,13118,13125,13132,13143,13144,13164,13183,13212,13245,13278,13318,13330,13350,13423,13442,13452,13503,13543,13544,13638,13645,13678,13704,13730,13750,13762,13838,13852,13863,13864,13965,13998,14007,14038,14050,14070,14143,14162,14172,14223,14264,14358,14398,14407,14408,14423,14424,14450,14463,14470,14482,14487,14500,14503,14504,14522,14552,14555,14558,14572,14583,14584,14594,14610,14623,14624,14630,14635,14642,14660,14664,14672,14675,14682,14685,14692,14696,14710,14712,14716,14718,14725,14728,14732,14744,14758,14762,14767,14768,14770,14784,14790,14791,14792,14801,14802,14810,14812,14824,14830,14832,14834,14840,14842,14843,14852,14854,14856,14860,14863,14864,14870,14872,14875,14878,14882,14887,14888,14892,14897,14902,14904,14912,14914,14915,14918,14922,14928,14930,14932,14936,14942,14943,14944,14945,14950,14951,14952,14954,14956,14962,14965,14970,14972,14974,14976,14980,14983,14984,14987,14989,14990,14994,14995,14998,15002,15003,15004,15007,15008,15012,15016,15017,15020,15022,15023,15024,15026,15030,15031,15032,15035,15036,15038,15041,15042,15044,15045,15046,15048,15050,15052,15055,15056,15057,15062,15063,15064,15065,15070,15072,15074,15075,15076,15078,15080,15082,15083,15085,15087,15088,15089,15090,15092,15094,15095,15096,15098,15100,15102,15103,15104,15105,15107,15109,15110,15112,15114,15120,15121,15123,15124,15126,15128,15129,15130,15131,15132,15134,15135,15138,15140,15141,15142,15144,15145,15146,15148,15149,15151,15152,15154,15155,15157,15158,15159,15160,15162,15163,15164,15167,15169,15170,15171,15172,15174,15175,15176,15177,15178,15179,15180,15181,15185,15186,15188,15189,15190,15191,15192,15193,15195,15196,15197,15198,15199,15200,15201,15202,15204,15206,15207,15208,15209,15210,15212,15213,15215,15217,15218,15219,15220,15221,15222,15223,15225,15226,15228,15229,15231,15232,15233,15234,15235,15236,15237,15238,15240,15242,15243,15244,15245,15246,15247,15248,15249,15250,15251,15254,15256,15257,15258,15260,15261,15262,15263,15265,15266,15267,15268,15269,15270,15271,15272,15274,15276,15277,15278,15279,15280,15281,15282,15283,15285,15286,15287,15288,15289,15290,15291,15292,15293,15294,15296,15297,15298,15299,15300,15301,15302,15303,15304,15305,15306,15307,15308,15309,15310,15311,15312,15314,15315,15316,15317,15318,15319,15320,15321,15322,15323,15324,15325,15326,15327,15328,15329,15330,15331,15332,15333,15334,15335,15336,15337,15338,15339,15340,15341,15342,15343,15344,15345,15346,15347,15348,15349,15350,15351,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> exhausted={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12305,12306,12307,12308,12309,12310,12311,12312,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12325,12326,12328,12329,12331,12332,12333,12334,12336,12338,12339,12341,12342,12343,12346,12349,12350,12351,12352,12356,12357,12359,12360,12363,12367,12368,12369,12370,12373,12375,12376,12378,12379,12380,12382,12383,12385,12389,12391,12392,12393,12394,12395,12396,12398,12400,12405,12406,12407,12409,12414,12416,12417,12423,12426,12427,12428,12431,12432,12433,12436,12439,12440,12442,12443,12444,12446,12447,12450,12451,12453,12458,12459,12460,12461,12467,12468,12469,12470,12472,12474,12475,12476,12479,12484,12485,12486,12488,12489,12493,12495,12498,12499,12500,12503,12504,12505,12507,12512,12517,12520,12523,12524,12526,12530,12533,12534,12535,12536,12538,12539,12541,12544,12545,12548,12550,12555,12558,12562,12571,12573,12577,12583,12588,12591,12592,12595,12597,12598,12605,12610,12612,12615,12625,12630,12643,12645,12660,12663,12667,12670,12678,12682,12687,12693,12702,12703,12715,12732,12750,12765,12783,12805,12817,12823,12835,12847,12855,12875,12895,12925,12967,12983,12990,13023,13047,13063,13125,13143,13183,13245,13423,13503,13543,13645,13863,13965,14143,14407,14423,14463,14470,14503,14555,14583,14623,14635,14675,14685,14725,14767,14791,14830,14843,14863,14875,14887,14897,14902,14915,14932,14943,14945,14950,14951,14956,14965,14974,14983,14984,14987,14989,14995,14998,15004,15007,15017,15023,15026,15031,15035,15041,15045,15052,15055,15063,15065,15070,15075,15076,15078,15083,15085,15087,15089,15094,15100,15103,15104,15107,15109,15121,15123,15124,15126,15131,15135,15140,15141,15144,15146,15148,15149,15152,15154,15159,15162,15167,15170,15172,15174,15176,15178,15180,15188,15189,15190,15192,15193,15197,15199,15201,15208,15210,15215,15217,15218,15219,15222,15223,15228,15229,15233,15235,15236,15242,15243,15244,15246,15247,15248,15257,15258,15261,15263,15266,15268,15270,15271,15276,15277,15278,15281,15282,15285,15286,15287,15289,15290,15291,15293,15296,15299,15300,15301,15302,15304,15307,15309,15312,15314,15315,15316,15317,15319,15320,15322,15323,15325,15326,15328,15329,15330,15331,15333,15335,15336,15337,15338,15339,15340,15341,15343,15345,15346,15347,15348,15349,15350,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            // Mode 2 uses actual receipt coverage solely as a priority, never a cut.
            const std::set<int> all_attempted={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12304,12305,12306,12307,12308,12309,12310,12311,12312,12313,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12324,12325,12326,12327,12328,12329,12330,12331,12332,12333,12334,12335,12336,12337,12338,12339,12340,12341,12342,12343,12344,12345,12346,12347,12348,12349,12350,12351,12352,12353,12355,12356,12357,12358,12359,12360,12361,12362,12363,12364,12366,12367,12368,12369,12370,12372,12373,12374,12375,12376,12377,12378,12379,12380,12381,12382,12383,12384,12385,12387,12388,12389,12390,12391,12392,12393,12394,12395,12396,12397,12398,12400,12401,12402,12403,12404,12405,12406,12407,12408,12409,12412,12413,12414,12416,12417,12418,12420,12421,12423,12424,12425,12426,12427,12428,12429,12430,12431,12432,12433,12435,12436,12437,12438,12439,12440,12441,12442,12443,12444,12445,12446,12447,12450,12451,12452,12453,12454,12455,12456,12457,12458,12459,12460,12461,12462,12465,12466,12467,12468,12469,12470,12472,12474,12475,12476,12478,12479,12480,12481,12483,12484,12485,12486,12487,12488,12489,12491,12492,12493,12495,12497,12498,12499,12500,12501,12502,12503,12504,12505,12506,12507,12508,12509,12511,12512,12514,12516,12517,12518,12519,12520,12521,12523,12524,12525,12526,12529,12530,12531,12533,12534,12535,12536,12537,12538,12539,12541,12543,12544,12545,12547,12548,12549,12550,12551,12552,12553,12555,12556,12557,12558,12562,12564,12565,12567,12568,12570,12571,12572,12573,12575,12576,12577,12580,12582,12583,12584,12585,12586,12588,12590,12591,12592,12594,12595,12596,12597,12598,12601,12602,12603,12604,12605,12606,12608,12609,12610,12612,12614,12615,12616,12620,12621,12623,12624,12625,12627,12630,12632,12634,12636,12638,12640,12642,12643,12644,12645,12648,12650,12652,12653,12654,12657,12658,12660,12662,12663,12664,12666,12667,12669,12670,12672,12674,12675,12677,12678,12682,12684,12687,12688,12690,12692,12693,12696,12697,12700,12702,12703,12704,12706,12710,12712,12714,12715,12716,12722,12725,12729,12730,12732,12735,12736,12740,12742,12744,12745,12750,12752,12754,12756,12758,12762,12763,12765,12768,12769,12770,12772,12774,12776,12780,12782,12783,12784,12790,12791,12792,12794,12798,12802,12804,12805,12808,12810,12812,12817,12822,12823,12824,12826,12830,12832,12834,12835,12837,12842,12844,12847,12850,12852,12855,12856,12860,12864,12866,12870,12872,12875,12876,12878,12882,12885,12892,12895,12896,12900,12902,12904,12912,12916,12918,12922,12925,12928,12930,12932,12936,12950,12952,12954,12958,12962,12967,12970,12972,12980,12983,12984,12990,12994,13002,13004,13010,13017,13020,13023,13024,13026,13030,13032,13042,13047,13052,13056,13062,13063,13072,13076,13082,13090,13092,13096,13104,13110,13112,13114,13118,13122,13125,13132,13143,13144,13152,13158,13162,13164,13170,13183,13184,13186,13190,13192,13202,13212,13216,13220,13236,13242,13245,13256,13260,13272,13278,13282,13292,13318,13330,13344,13350,13390,13402,13423,13432,13442,13452,13472,13478,13492,13503,13504,13510,13522,13530,13543,13544,13550,13602,13612,13632,13638,13645,13652,13672,13678,13704,13710,13730,13750,13762,13792,13796,13802,13812,13832,13838,13852,13863,13864,13890,13904,13910,13932,13940,13962,13965,13976,13992,13998,14007,14012,14038,14050,14064,14070,14110,14122,14143,14152,14162,14172,14192,14198,14212,14223,14224,14230,14250,14264,14270,14322,14332,14352,14358,14372,14384,14392,14398,14402,14407,14408,14423,14424,14430,14431,14432,14442,14450,14452,14463,14470,14482,14487,14492,14496,14500,14503,14504,14512,14516,14518,14522,14532,14542,14544,14550,14552,14555,14558,14562,14568,14572,14583,14584,14590,14591,14592,14594,14610,14612,14620,14623,14624,14630,14632,14635,14638,14642,14644,14652,14657,14660,14662,14664,14672,14675,14678,14682,14685,14690,14692,14696,14702,14704,14710,14712,14716,14718,14722,14725,14728,14730,14732,14736,14740,14744,14750,14751,14752,14754,14758,14762,14764,14767,14768,14770,14772,14780,14782,14784,14790,14791,14792,14798,14801,14802,14804,14810,14812,14816,14817,14820,14824,14826,14830,14832,14834,14838,14840,14842,14843,14850,14852,14854,14856,14860,14862,14863,14864,14870,14872,14874,14875,14876,14878,14882,14884,14887,14888,14892,14897,14900,14902,14904,14906,14910,14911,14912,14914,14915,14918,14922,14928,14930,14932,14935,14936,14937,14940,14942,14943,14944,14945,14950,14951,14952,14954,14956,14958,14960,14961,14962,14964,14965,14970,14972,14974,14976,14977,14978,14980,14983,14984,14985,14987,14989,14990,14992,14994,14995,14998,15000,15002,15003,15004,15007,15008,15010,15012,15013,15014,15016,15017,15020,15022,15023,15024,15026,15028,15030,15031,15032,15035,15036,15037,15038,15041,15042,15044,15045,15046,15048,15050,15052,15053,15055,15056,15057,15059,15060,15062,15063,15064,15065,15066,15070,15071,15072,15074,15075,15076,15078,15079,15080,15082,15083,15085,15086,15087,15088,15089,15090,15092,15094,15095,15096,15098,15100,15102,15103,15104,15105,15107,15109,15110,15111,15112,15113,15114,15116,15119,15120,15121,15122,15123,15124,15126,15127,15128,15129,15130,15131,15132,15134,15135,15136,15138,15140,15141,15142,15144,15145,15146,15148,15149,15151,15152,15154,15155,15157,15158,15159,15160,15162,15163,15164,15167,15168,15169,15170,15171,15172,15174,15175,15176,15177,15178,15179,15180,15181,15183,15185,15186,15188,15189,15190,15191,15192,15193,15194,15195,15196,15197,15198,15199,15200,15201,15202,15204,15206,15207,15208,15209,15210,15212,15213,15214,15215,15217,15218,15219,15220,15221,15222,15223,15225,15226,15228,15229,15231,15232,15233,15234,15235,15236,15237,15238,15240,15242,15243,15244,15245,15246,15247,15248,15249,15250,15251,15253,15254,15255,15256,15257,15258,15260,15261,15262,15263,15264,15265,15266,15267,15268,15269,15270,15271,15272,15274,15276,15277,15278,15279,15280,15281,15282,15283,15285,15286,15287,15288,15289,15290,15291,15292,15293,15294,15295,15296,15297,15298,15299,15300,15301,15302,15303,15304,15305,15306,15307,15308,15309,15310,15311,15312,15314,15315,15316,15317,15318,15319,15320,15321,15322,15323,15324,15325,15326,15327,15328,15329,15330,15331,15332,15333,15334,15335,15336,15337,15338,15339,15340,15341,15342,15343,15344,15345,15346,15347,15348,15349,15350,15351,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> all_exhausted={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12305,12306,12307,12308,12309,12310,12311,12312,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12325,12326,12328,12329,12330,12331,12332,12333,12334,12336,12338,12339,12341,12342,12343,12345,12346,12349,12350,12351,12352,12355,12356,12357,12359,12360,12363,12367,12368,12369,12370,12373,12375,12376,12378,12379,12380,12382,12383,12385,12389,12391,12392,12393,12394,12395,12396,12398,12400,12402,12405,12406,12407,12409,12414,12416,12417,12423,12426,12427,12428,12429,12431,12432,12433,12436,12439,12440,12442,12443,12444,12446,12447,12450,12451,12452,12453,12456,12458,12459,12460,12461,12467,12468,12469,12470,12472,12474,12475,12476,12479,12484,12485,12486,12488,12489,12493,12495,12498,12499,12500,12503,12504,12505,12507,12512,12517,12518,12520,12523,12524,12526,12530,12533,12534,12535,12536,12538,12539,12541,12544,12545,12548,12550,12551,12553,12555,12558,12562,12565,12567,12571,12573,12575,12577,12583,12588,12591,12592,12595,12597,12598,12601,12605,12610,12612,12615,12621,12625,12627,12630,12643,12645,12660,12663,12667,12670,12678,12682,12687,12693,12697,12702,12703,12715,12732,12735,12745,12750,12763,12765,12783,12791,12805,12817,12823,12835,12847,12855,12875,12885,12895,12925,12967,12983,12990,13023,13047,13063,13125,13143,13183,13245,13423,13503,13543,13645,13863,13965,14143,14407,14423,14431,14463,14470,14503,14555,14583,14623,14635,14657,14675,14685,14725,14751,14767,14791,14830,14843,14863,14875,14887,14897,14902,14911,14915,14932,14935,14943,14945,14950,14951,14956,14965,14974,14983,14984,14987,14989,14995,14998,15004,15007,15013,15017,15023,15026,15031,15035,15037,15041,15045,15052,15055,15059,15063,15065,15070,15075,15076,15078,15083,15085,15087,15089,15094,15100,15103,15104,15107,15109,15111,15121,15123,15124,15126,15131,15135,15140,15141,15144,15146,15148,15149,15152,15154,15159,15162,15167,15170,15172,15174,15176,15178,15180,15188,15189,15190,15192,15193,15197,15199,15201,15208,15210,15215,15217,15218,15219,15222,15223,15228,15229,15233,15235,15236,15242,15243,15244,15246,15247,15248,15255,15257,15258,15261,15263,15266,15268,15270,15271,15276,15277,15278,15281,15282,15285,15286,15287,15289,15290,15291,15293,15296,15299,15300,15301,15302,15304,15307,15309,15312,15314,15315,15316,15317,15319,15320,15322,15323,15325,15326,15328,15329,15330,15331,15333,15335,15336,15337,15338,15339,15340,15341,15343,15345,15346,15347,15348,15349,15350,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::map<int,int> deep_score={{12324,31},{12347,31},{12374,31},{12377,32},{12384,32},{12397,34},{12445,32},{12454,32},{12491,34},{12492,31},{12497,31},{12501,32},{12511,34},{12529,33},{12547,34},{12549,31},{12557,32},{12596,30},{12603,33},{12604,33},{12606,30},{12608,33},{12609,34},{12614,33},{12623,36},{12648,32},{12653,36},{12654,32},{12658,31},{12662,34},{12669,33},{12674,36},{12675,33},{12677,34},{12688,34},{12714,34},{12725,33},{12729,35},{12756,31},{12768,35},{12769,33},{12770,32},{12776,34},{12782,34},{12794,32},{12798,32},{12808,30},{12834,33},{12837,34},{12842,33},{12866,33},{12872,37},{12878,32},{12896,38},{12900,30},{12902,32},{12916,30},{12928,33},{12930,32},{12936,36},{12950,32},{12954,32},{12962,32},{12980,33},{12994,34},{13002,35},{13004,33},{13017,35},{13026,35},{13032,34},{13052,35},{13056,34},{13076,33},{13082,33},{13090,34},{13096,33},{13104,33},{13112,33},{13114,34},{13122,35},{13152,33},{13158,32},{13162,30},{13170,34},{13184,31},{13186,33},{13190,32},{13192,34},{13202,33},{13216,36},{13220,32},{13236,33},{13242,33},{13256,33},{13260,35},{13272,35},{13282,33},{13292,33},{13344,32},{13390,34},{13402,35},{13432,32},{13472,33},{13478,32},{13492,32},{13504,35},{13510,33},{13522,34},{13530,32},{13550,32},{13602,32},{13612,33},{13632,33},{13652,34},{13672,34},{13710,33},{13792,34},{13796,31},{13802,32},{13812,31},{13832,34},{13890,33},{13904,38},{13910,36},{13932,31},{13940,33},{13962,31},{13976,35},{13992,32},{14012,32},{14064,36},{14110,33},{14122,33},{14152,35},{14192,32},{14198,33},{14212,35},{14224,37},{14230,32},{14250,32},{14270,36},{14322,35},{14332,35},{14352,34},{14372,35},{14384,33},{14392,34},{14402,33},{14430,34},{14432,33},{14442,32},{14452,37},{14492,34},{14496,32},{14512,33},{14516,36},{14518,32},{14532,32},{14542,33},{14544,34},{14550,36},{14562,32},{14568,34},{14590,32},{14591,31},{14592,32},{14612,35},{14620,34},{14632,35},{14638,32},{14644,32},{14652,35},{14662,35},{14678,32},{14690,32},{14702,35},{14704,35},{14722,34},{14730,31},{14736,33},{14740,34},{14750,32},{14752,32},{14754,35},{14764,31},{14772,32},{14780,31},{14782,32},{14798,33},{14804,33},{14816,34},{14817,33},{14820,31},{14826,35},{14838,33},{14850,34},{14862,34},{14874,32},{14876,33},{14884,33},{14900,33},{14906,31},{14910,31},{14937,32},{14940,32},{14958,33},{14960,34},{14961,34},{14964,33},{14977,36},{14978,32},{14985,34},{14992,34},{15000,34},{15010,32},{15014,33},{15028,34},{15053,31},{15060,31},{15066,33},{15071,36},{15079,34},{15086,31},{15113,33},{15116,34},{15119,31},{15122,35},{15127,34},{15136,33},{15168,36},{15183,33},{15194,33},{15214,33},{15253,31},{15264,33},{15295,33}};
            const std::set<int> exhausted74={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12305,12306,12307,12308,12309,12310,12311,12312,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12325,12326,12328,12329,12330,12331,12332,12333,12334,12336,12338,12339,12341,12342,12343,12345,12346,12349,12350,12351,12352,12355,12356,12357,12359,12360,12363,12367,12368,12369,12370,12373,12375,12376,12378,12379,12380,12382,12383,12385,12389,12391,12392,12393,12394,12395,12396,12398,12400,12402,12405,12406,12407,12409,12414,12416,12417,12423,12426,12427,12428,12429,12431,12432,12433,12436,12439,12440,12442,12443,12444,12446,12447,12450,12451,12452,12453,12456,12458,12459,12460,12461,12467,12468,12469,12470,12472,12474,12475,12476,12479,12484,12485,12486,12488,12489,12493,12495,12498,12499,12500,12503,12504,12505,12507,12511,12512,12517,12518,12520,12523,12524,12526,12530,12533,12534,12535,12536,12538,12539,12541,12544,12545,12547,12548,12550,12551,12553,12555,12558,12562,12565,12567,12571,12573,12575,12577,12583,12588,12591,12592,12595,12597,12598,12601,12605,12610,12612,12615,12621,12623,12625,12627,12630,12643,12645,12653,12660,12663,12667,12670,12674,12678,12682,12687,12693,12697,12702,12703,12715,12729,12732,12735,12745,12750,12763,12765,12783,12791,12805,12817,12823,12835,12847,12855,12875,12885,12895,12896,12925,12967,12983,12990,13002,13017,13023,13047,13063,13125,13143,13183,13245,13260,13402,13423,13503,13504,13543,13645,13863,13904,13965,14143,14152,14212,14224,14270,14332,14372,14407,14423,14431,14452,14463,14470,14503,14550,14555,14583,14612,14623,14632,14635,14652,14657,14662,14675,14685,14702,14704,14725,14751,14754,14767,14791,14826,14830,14843,14863,14875,14887,14897,14902,14911,14915,14932,14935,14943,14945,14950,14951,14956,14961,14965,14974,14977,14983,14984,14987,14989,14995,14998,15004,15007,15013,15017,15023,15026,15031,15035,15037,15041,15045,15052,15055,15059,15063,15065,15070,15071,15075,15076,15078,15083,15085,15087,15089,15094,15100,15103,15104,15107,15109,15111,15116,15121,15122,15123,15124,15126,15131,15135,15140,15141,15144,15146,15148,15149,15152,15154,15159,15162,15167,15168,15170,15172,15174,15176,15178,15180,15188,15189,15190,15192,15193,15197,15199,15201,15208,15210,15215,15217,15218,15219,15222,15223,15228,15229,15233,15235,15236,15242,15243,15244,15246,15247,15248,15255,15257,15258,15261,15263,15266,15268,15270,15271,15276,15277,15278,15281,15282,15285,15286,15287,15289,15290,15291,15293,15296,15299,15300,15301,15302,15304,15307,15309,15312,15314,15315,15316,15317,15319,15320,15322,15323,15325,15326,15328,15329,15330,15331,15333,15335,15336,15337,15338,15339,15340,15341,15343,15345,15346,15347,15348,15349,15350,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> attempted75={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12304,12305,12306,12307,12308,12309,12310,12311,12312,12313,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12324,12325,12326,12327,12328,12329,12330,12331,12332,12333,12334,12335,12336,12337,12338,12339,12340,12341,12342,12343,12344,12345,12346,12347,12348,12349,12350,12351,12352,12353,12354,12355,12356,12357,12358,12359,12360,12361,12362,12363,12364,12366,12367,12368,12369,12370,12371,12372,12373,12374,12375,12376,12377,12378,12379,12380,12381,12382,12383,12384,12385,12386,12387,12388,12389,12390,12391,12392,12393,12394,12395,12396,12397,12398,12400,12401,12402,12403,12404,12405,12406,12407,12408,12409,12410,12411,12412,12413,12414,12415,12416,12417,12418,12420,12421,12423,12424,12425,12426,12427,12428,12429,12430,12431,12432,12433,12435,12436,12437,12438,12439,12440,12441,12442,12443,12444,12445,12446,12447,12450,12451,12452,12453,12454,12455,12456,12457,12458,12459,12460,12461,12462,12465,12466,12467,12468,12469,12470,12471,12472,12474,12475,12476,12478,12479,12480,12481,12483,12484,12485,12486,12487,12488,12489,12491,12492,12493,12495,12496,12497,12498,12499,12500,12501,12502,12503,12504,12505,12506,12507,12508,12509,12511,12512,12514,12516,12517,12518,12519,12520,12521,12523,12524,12525,12526,12529,12530,12531,12533,12534,12535,12536,12537,12538,12539,12540,12541,12543,12544,12545,12547,12548,12549,12550,12551,12552,12553,12554,12555,12556,12557,12558,12562,12564,12565,12567,12568,12569,12570,12571,12572,12573,12575,12576,12577,12578,12580,12582,12583,12584,12585,12586,12588,12590,12591,12592,12594,12595,12596,12597,12598,12601,12602,12603,12604,12605,12606,12608,12609,12610,12612,12614,12615,12616,12619,12620,12621,12622,12623,12624,12625,12627,12630,12631,12632,12634,12636,12638,12640,12642,12643,12644,12645,12648,12649,12650,12652,12653,12654,12657,12658,12660,12662,12663,12664,12666,12667,12669,12670,12672,12673,12674,12675,12677,12678,12682,12684,12687,12688,12690,12692,12693,12696,12697,12700,12702,12703,12704,12706,12710,12711,12712,12714,12715,12716,12717,12718,12722,12725,12729,12730,12732,12735,12736,12740,12742,12744,12745,12750,12752,12754,12756,12758,12762,12763,12764,12765,12768,12769,12770,12772,12774,12776,12780,12782,12783,12784,12787,12790,12791,12792,12794,12798,12802,12804,12805,12808,12810,12812,12813,12816,12817,12820,12822,12823,12824,12826,12830,12832,12834,12835,12837,12838,12842,12844,12847,12850,12852,12855,12856,12857,12859,12860,12863,12864,12865,12866,12870,12872,12874,12875,12876,12878,12882,12885,12889,12892,12895,12896,12898,12900,12902,12904,12912,12916,12918,12922,12924,12925,12928,12930,12932,12936,12940,12942,12944,12950,12951,12952,12954,12958,12962,12967,12968,12970,12972,12980,12983,12984,12990,12992,12994,12998,13002,13003,13004,13010,13017,13020,13023,13024,13026,13030,13032,13038,13042,13047,13052,13056,13060,13062,13063,13064,13070,13072,13076,13082,13090,13092,13096,13100,13104,13105,13110,13112,13114,13118,13122,13125,13132,13140,13143,13144,13152,13158,13162,13164,13170,13172,13177,13183,13184,13186,13190,13192,13202,13212,13216,13220,13236,13242,13245,13256,13260,13264,13272,13278,13282,13288,13292,13304,13311,13312,13318,13330,13344,13350,13352,13370,13380,13384,13390,13402,13416,13423,13432,13442,13452,13462,13472,13478,13492,13503,13504,13510,13512,13522,13530,13543,13544,13550,13564,13576,13584,13602,13612,13624,13632,13638,13645,13652,13672,13678,13682,13688,13690,13704,13710,13722,13730,13740,13750,13762,13772,13776,13780,13784,13792,13796,13802,13812,13824,13830,13832,13838,13852,13863,13864,13872,13890,13904,13910,13912,13922,13932,13940,13956,13962,13965,13976,13992,13998,14002,14007,14008,14012,14024,14031,14038,14050,14064,14070,14072,14090,14100,14104,14110,14122,14136,14143,14152,14162,14172,14182,14192,14198,14212,14223,14224,14230,14232,14242,14250,14264,14270,14282,14284,14296,14304,14312,14322,14332,14336,14344,14352,14358,14372,14384,14392,14398,14402,14407,14408,14410,14422,14423,14424,14430,14431,14432,14442,14450,14452,14460,14463,14470,14472,14482,14487,14492,14496,14500,14503,14504,14510,14512,14516,14518,14522,14524,14532,14542,14544,14550,14552,14555,14558,14562,14568,14570,14572,14576,14583,14584,14590,14591,14592,14594,14598,14602,14610,14612,14614,14620,14623,14624,14630,14632,14635,14638,14642,14644,14648,14652,14656,14657,14660,14662,14664,14672,14675,14676,14678,14682,14685,14690,14692,14696,14700,14702,14704,14710,14712,14714,14716,14718,14722,14725,14728,14730,14732,14736,14738,14740,14744,14750,14751,14752,14754,14758,14762,14764,14767,14768,14770,14772,14777,14780,14782,14784,14786,14790,14791,14792,14798,14801,14802,14804,14810,14812,14816,14817,14820,14822,14824,14825,14826,14830,14832,14834,14838,14840,14842,14843,14850,14852,14854,14856,14860,14862,14863,14864,14870,14872,14874,14875,14876,14878,14882,14884,14887,14888,14890,14892,14893,14896,14897,14900,14902,14904,14906,14910,14911,14912,14914,14915,14918,14922,14924,14926,14928,14930,14932,14934,14935,14936,14937,14940,14942,14943,14944,14945,14950,14951,14952,14954,14956,14958,14960,14961,14962,14963,14964,14965,14968,14969,14970,14972,14974,14976,14977,14978,14980,14982,14983,14984,14985,14986,14987,14989,14990,14992,14994,14995,14998,15000,15002,15003,15004,15007,15008,15010,15012,15013,15014,15016,15017,15020,15022,15023,15024,15026,15028,15030,15031,15032,15034,15035,15036,15037,15038,15041,15042,15044,15045,15046,15048,15050,15052,15053,15055,15056,15057,15058,15059,15060,15062,15063,15064,15065,15066,15070,15071,15072,15074,15075,15076,15078,15079,15080,15082,15083,15084,15085,15086,15087,15088,15089,15090,15092,15094,15095,15096,15097,15098,15100,15102,15103,15104,15105,15106,15107,15109,15110,15111,15112,15113,15114,15116,15119,15120,15121,15122,15123,15124,15126,15127,15128,15129,15130,15131,15132,15134,15135,15136,15138,15140,15141,15142,15143,15144,15145,15146,15148,15149,15151,15152,15154,15155,15157,15158,15159,15160,15162,15163,15164,15167,15168,15169,15170,15171,15172,15174,15175,15176,15177,15178,15179,15180,15181,15183,15185,15186,15188,15189,15190,15191,15192,15193,15194,15195,15196,15197,15198,15199,15200,15201,15202,15204,15205,15206,15207,15208,15209,15210,15212,15213,15214,15215,15217,15218,15219,15220,15221,15222,15223,15225,15226,15228,15229,15231,15232,15233,15234,15235,15236,15237,15238,15240,15242,15243,15244,15245,15246,15247,15248,15249,15250,15251,15253,15254,15255,15256,15257,15258,15259,15260,15261,15262,15263,15264,15265,15266,15267,15268,15269,15270,15271,15272,15274,15276,15277,15278,15279,15280,15281,15282,15283,15285,15286,15287,15288,15289,15290,15291,15292,15293,15294,15295,15296,15297,15298,15299,15300,15301,15302,15303,15304,15305,15306,15307,15308,15309,15310,15311,15312,15314,15315,15316,15317,15318,15319,15320,15321,15322,15323,15324,15325,15326,15327,15328,15329,15330,15331,15332,15333,15334,15335,15336,15337,15338,15339,15340,15341,15342,15343,15344,15345,15346,15347,15348,15349,15350,15351,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> exhausted75={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12305,12306,12307,12308,12309,12310,12311,12312,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12325,12326,12328,12329,12330,12331,12332,12333,12334,12336,12338,12339,12341,12342,12343,12345,12346,12349,12350,12351,12352,12354,12355,12356,12357,12359,12360,12363,12367,12368,12369,12370,12371,12373,12375,12376,12378,12379,12380,12382,12383,12385,12386,12389,12391,12392,12393,12394,12395,12396,12398,12400,12402,12405,12406,12407,12409,12411,12414,12415,12416,12417,12423,12426,12427,12428,12429,12431,12432,12433,12436,12439,12440,12442,12443,12444,12446,12447,12450,12451,12452,12453,12456,12458,12459,12460,12461,12467,12468,12469,12470,12471,12472,12474,12475,12476,12479,12484,12485,12486,12488,12489,12493,12495,12496,12498,12499,12500,12503,12504,12505,12507,12511,12512,12517,12518,12520,12523,12524,12526,12530,12533,12534,12535,12536,12538,12539,12540,12541,12544,12545,12547,12548,12550,12551,12553,12555,12558,12562,12565,12567,12569,12571,12573,12575,12577,12583,12588,12591,12592,12595,12597,12598,12601,12605,12610,12612,12615,12619,12621,12623,12625,12627,12630,12631,12643,12645,12649,12653,12660,12663,12667,12670,12673,12674,12678,12682,12687,12693,12697,12702,12703,12711,12715,12717,12729,12732,12735,12745,12750,12763,12765,12783,12787,12791,12805,12813,12817,12823,12835,12847,12855,12857,12859,12865,12875,12885,12889,12895,12896,12925,12951,12967,12983,12990,13002,13003,13017,13023,13047,13063,13105,13125,13143,13177,13183,13245,13260,13311,13402,13423,13503,13504,13543,13645,13863,13904,13965,14031,14143,14152,14212,14224,14270,14332,14372,14407,14423,14431,14452,14463,14470,14503,14550,14555,14583,14612,14614,14623,14632,14635,14652,14657,14662,14675,14685,14702,14704,14725,14751,14754,14767,14777,14791,14825,14826,14830,14843,14863,14875,14887,14893,14897,14902,14911,14915,14932,14935,14943,14945,14950,14951,14956,14961,14963,14965,14974,14977,14983,14984,14987,14989,14995,14998,15004,15007,15013,15017,15023,15026,15031,15035,15037,15041,15045,15052,15055,15059,15063,15065,15070,15071,15075,15076,15078,15083,15085,15087,15089,15094,15097,15100,15103,15104,15107,15109,15111,15116,15121,15122,15123,15124,15126,15131,15135,15140,15141,15143,15144,15146,15148,15149,15152,15154,15159,15162,15167,15168,15170,15172,15174,15176,15178,15180,15188,15189,15190,15192,15193,15197,15199,15201,15205,15208,15210,15215,15217,15218,15219,15222,15223,15228,15229,15233,15235,15236,15242,15243,15244,15246,15247,15248,15255,15257,15258,15261,15263,15266,15268,15270,15271,15276,15277,15278,15281,15282,15285,15286,15287,15289,15290,15291,15293,15296,15299,15300,15301,15302,15304,15307,15309,15312,15314,15315,15316,15317,15319,15320,15322,15323,15325,15326,15328,15329,15330,15331,15333,15335,15336,15337,15338,15339,15340,15341,15343,15345,15346,15347,15348,15349,15350,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> attempted76={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12304,12305,12306,12307,12308,12309,12310,12311,12312,12313,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12324,12325,12326,12327,12328,12329,12330,12331,12332,12333,12334,12335,12336,12337,12338,12339,12340,12341,12342,12343,12344,12345,12346,12347,12348,12349,12350,12351,12352,12353,12354,12355,12356,12357,12358,12359,12360,12361,12362,12363,12364,12366,12367,12368,12369,12370,12371,12372,12373,12374,12375,12376,12377,12378,12379,12380,12381,12382,12383,12384,12385,12386,12387,12388,12389,12390,12391,12392,12393,12394,12395,12396,12397,12398,12400,12401,12402,12403,12404,12405,12406,12407,12408,12409,12410,12411,12412,12413,12414,12415,12416,12417,12418,12420,12421,12423,12424,12425,12426,12427,12428,12429,12430,12431,12432,12433,12435,12436,12437,12438,12439,12440,12441,12442,12443,12444,12445,12446,12447,12450,12451,12452,12453,12454,12455,12456,12457,12458,12459,12460,12461,12462,12464,12465,12466,12467,12468,12469,12470,12471,12472,12474,12475,12476,12478,12479,12480,12481,12483,12484,12485,12486,12487,12488,12489,12491,12492,12493,12495,12496,12497,12498,12499,12500,12501,12502,12503,12504,12505,12506,12507,12508,12509,12511,12512,12514,12515,12516,12517,12518,12519,12520,12521,12523,12524,12525,12526,12529,12530,12531,12533,12534,12535,12536,12537,12538,12539,12540,12541,12543,12544,12545,12546,12547,12548,12549,12550,12551,12552,12553,12554,12555,12556,12557,12558,12562,12564,12565,12567,12568,12569,12570,12571,12572,12573,12575,12576,12577,12578,12580,12582,12583,12584,12585,12586,12588,12590,12591,12592,12594,12595,12596,12597,12598,12601,12602,12603,12604,12605,12606,12608,12609,12610,12612,12614,12615,12616,12619,12620,12621,12622,12623,12624,12625,12627,12630,12631,12632,12634,12635,12636,12638,12640,12642,12643,12644,12645,12648,12649,12650,12652,12653,12654,12656,12657,12658,12660,12662,12663,12664,12666,12667,12669,12670,12672,12673,12674,12675,12677,12678,12682,12683,12684,12686,12687,12688,12690,12692,12693,12696,12697,12699,12700,12702,12703,12704,12705,12706,12708,12710,12711,12712,12714,12715,12716,12717,12718,12722,12725,12726,12728,12729,12730,12732,12735,12736,12738,12740,12742,12744,12745,12749,12750,12752,12754,12755,12756,12758,12760,12762,12763,12764,12765,12768,12769,12770,12772,12774,12776,12780,12782,12783,12784,12785,12787,12790,12791,12792,12794,12798,12802,12804,12805,12808,12810,12812,12813,12816,12817,12820,12822,12823,12824,12825,12826,12830,12832,12834,12835,12837,12838,12842,12843,12844,12847,12850,12852,12855,12856,12857,12859,12860,12863,12864,12865,12866,12870,12872,12874,12875,12876,12878,12882,12884,12885,12889,12892,12895,12896,12898,12900,12902,12904,12910,12912,12915,12916,12918,12922,12924,12925,12928,12930,12932,12936,12940,12942,12944,12945,12950,12951,12952,12954,12955,12958,12962,12965,12967,12968,12970,12972,12974,12976,12980,12983,12984,12990,12991,12992,12994,12998,13000,13002,13003,13004,13010,13012,13017,13020,13023,13024,13026,13030,13032,13038,13042,13047,13050,13052,13056,13060,13062,13063,13064,13070,13072,13075,13076,13082,13090,13092,13096,13100,13104,13105,13110,13112,13114,13118,13122,13125,13128,13132,13140,13143,13144,13151,13152,13154,13158,13162,13164,13170,13172,13177,13183,13184,13186,13190,13192,13202,13212,13216,13220,13224,13230,13236,13242,13245,13252,13256,13260,13264,13272,13276,13278,13282,13288,13292,13304,13311,13312,13318,13330,13332,13344,13350,13352,13362,13370,13372,13380,13384,13390,13402,13412,13416,13420,13423,13424,13432,13442,13452,13462,13464,13472,13474,13478,13488,13492,13503,13504,13510,13512,13522,13530,13543,13544,13550,13558,13562,13564,13572,13576,13580,13584,13592,13602,13612,13616,13622,13624,13632,13636,13638,13645,13652,13660,13664,13670,13672,13674,13678,13682,13688,13690,13692,13704,13710,13711,13712,13722,13724,13730,13740,13744,13750,13752,13762,13772,13776,13780,13782,13784,13790,13792,13796,13802,13812,13824,13830,13832,13838,13842,13848,13852,13863,13864,13871,13872,13874,13878,13882,13884,13890,13892,13904,13910,13912,13922,13932,13936,13940,13944,13956,13962,13965,13976,13980,13984,13992,13998,14002,14007,14008,14012,14024,14031,14032,14038,14050,14064,14070,14072,14082,14090,14092,14100,14104,14110,14122,14132,14136,14140,14143,14144,14152,14162,14172,14182,14184,14192,14198,14208,14212,14223,14224,14230,14232,14242,14250,14264,14270,14278,14282,14284,14292,14296,14300,14304,14306,14312,14322,14332,14336,14342,14344,14350,14352,14356,14358,14372,14380,14384,14390,14392,14394,14398,14402,14407,14408,14410,14412,14422,14423,14424,14430,14431,14432,14438,14442,14444,14450,14452,14456,14460,14463,14464,14470,14472,14482,14487,14492,14496,14500,14502,14503,14504,14510,14512,14516,14518,14522,14524,14532,14540,14542,14544,14550,14552,14555,14558,14562,14568,14570,14572,14576,14582,14583,14584,14590,14591,14592,14594,14598,14602,14604,14605,14610,14612,14614,14620,14623,14624,14630,14632,14634,14635,14638,14642,14643,14644,14648,14652,14656,14657,14660,14662,14663,14664,14666,14670,14672,14675,14676,14678,14682,14684,14685,14690,14692,14696,14700,14702,14704,14710,14712,14714,14715,14716,14718,14722,14725,14728,14730,14732,14736,14738,14740,14742,14744,14745,14750,14751,14752,14754,14758,14762,14764,14765,14767,14768,14770,14772,14774,14776,14777,14780,14782,14784,14786,14790,14791,14792,14795,14798,14801,14802,14804,14808,14810,14812,14816,14817,14820,14822,14823,14824,14825,14826,14830,14832,14834,14838,14840,14842,14843,14844,14845,14850,14852,14854,14856,14860,14862,14863,14864,14870,14872,14874,14875,14876,14878,14882,14884,14887,14888,14889,14890,14892,14893,14894,14896,14897,14898,14900,14902,14904,14906,14910,14911,14912,14914,14915,14918,14922,14924,14925,14926,14928,14930,14932,14934,14935,14936,14937,14940,14942,14943,14944,14945,14946,14948,14950,14951,14952,14954,14956,14958,14960,14961,14962,14963,14964,14965,14968,14969,14970,14972,14974,14976,14977,14978,14980,14982,14983,14984,14985,14986,14987,14989,14990,14992,14994,14995,14996,14998,15000,15002,15003,15004,15005,15007,15008,15010,15012,15013,15014,15016,15017,15020,15022,15023,15024,15026,15028,15030,15031,15032,15034,15035,15036,15037,15038,15041,15042,15044,15045,15046,15048,15050,15052,15053,15055,15056,15057,15058,15059,15060,15062,15063,15064,15065,15066,15070,15071,15072,15074,15075,15076,15078,15079,15080,15081,15082,15083,15084,15085,15086,15087,15088,15089,15090,15092,15094,15095,15096,15097,15098,15100,15102,15103,15104,15105,15106,15107,15109,15110,15111,15112,15113,15114,15115,15116,15119,15120,15121,15122,15123,15124,15126,15127,15128,15129,15130,15131,15132,15134,15135,15136,15138,15140,15141,15142,15143,15144,15145,15146,15148,15149,15151,15152,15154,15155,15157,15158,15159,15160,15161,15162,15163,15164,15167,15168,15169,15170,15171,15172,15174,15175,15176,15177,15178,15179,15180,15181,15183,15185,15186,15188,15189,15190,15191,15192,15193,15194,15195,15196,15197,15198,15199,15200,15201,15202,15204,15205,15206,15207,15208,15209,15210,15212,15213,15214,15215,15216,15217,15218,15219,15220,15221,15222,15223,15225,15226,15228,15229,15230,15231,15232,15233,15234,15235,15236,15237,15238,15240,15242,15243,15244,15245,15246,15247,15248,15249,15250,15251,15253,15254,15255,15256,15257,15258,15259,15260,15261,15262,15263,15264,15265,15266,15267,15268,15269,15270,15271,15272,15274,15276,15277,15278,15279,15280,15281,15282,15283,15285,15286,15287,15288,15289,15290,15291,15292,15293,15294,15295,15296,15297,15298,15299,15300,15301,15302,15303,15304,15305,15306,15307,15308,15309,15310,15311,15312,15314,15315,15316,15317,15318,15319,15320,15321,15322,15323,15324,15325,15326,15327,15328,15329,15330,15331,15332,15333,15334,15335,15336,15337,15338,15339,15340,15341,15342,15343,15344,15345,15346,15347,15348,15349,15350,15351,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> exhausted76={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12305,12306,12307,12308,12309,12310,12311,12312,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12325,12326,12328,12329,12330,12331,12332,12333,12334,12336,12338,12339,12341,12342,12343,12345,12346,12349,12350,12351,12352,12354,12355,12356,12357,12359,12360,12363,12367,12368,12369,12370,12371,12373,12375,12376,12378,12379,12380,12382,12383,12385,12386,12389,12391,12392,12393,12394,12395,12396,12398,12400,12402,12405,12406,12407,12409,12411,12414,12415,12416,12417,12423,12426,12427,12428,12429,12431,12432,12433,12436,12439,12440,12442,12443,12444,12446,12447,12450,12451,12452,12453,12456,12458,12459,12460,12461,12464,12467,12468,12469,12470,12471,12472,12474,12475,12476,12479,12484,12485,12486,12488,12489,12493,12495,12496,12498,12499,12500,12503,12504,12505,12507,12511,12512,12515,12517,12518,12520,12523,12524,12526,12530,12533,12534,12535,12536,12538,12539,12540,12541,12544,12545,12546,12547,12548,12550,12551,12553,12555,12558,12562,12565,12567,12569,12571,12573,12575,12577,12583,12588,12591,12592,12595,12597,12598,12601,12605,12610,12612,12615,12619,12621,12623,12625,12627,12630,12631,12635,12643,12645,12649,12653,12660,12663,12667,12670,12673,12674,12678,12682,12683,12687,12693,12697,12699,12702,12703,12711,12715,12717,12729,12732,12735,12745,12749,12750,12755,12763,12765,12783,12787,12791,12805,12813,12817,12823,12835,12847,12855,12857,12859,12865,12875,12885,12889,12895,12896,12915,12925,12951,12955,12967,12983,12990,12991,13002,13003,13017,13023,13047,13063,13075,13105,13125,13143,13177,13183,13245,13260,13311,13402,13423,13503,13504,13543,13645,13863,13904,13965,14031,14143,14152,14212,14224,14270,14332,14372,14407,14423,14431,14452,14463,14470,14503,14550,14555,14583,14605,14612,14614,14623,14632,14635,14652,14657,14662,14663,14675,14685,14702,14704,14725,14751,14754,14765,14767,14777,14791,14795,14823,14825,14826,14830,14843,14845,14863,14875,14887,14893,14897,14902,14911,14915,14925,14932,14935,14943,14945,14950,14951,14956,14961,14963,14965,14974,14977,14983,14984,14987,14989,14995,14998,15004,15005,15007,15013,15017,15023,15026,15031,15035,15037,15041,15045,15052,15055,15059,15063,15065,15070,15071,15075,15076,15078,15083,15085,15087,15089,15094,15097,15100,15103,15104,15107,15109,15111,15115,15116,15121,15122,15123,15124,15126,15131,15135,15140,15141,15143,15144,15146,15148,15149,15152,15154,15159,15161,15162,15167,15168,15170,15172,15174,15176,15178,15180,15188,15189,15190,15192,15193,15197,15199,15201,15205,15208,15210,15215,15217,15218,15219,15222,15223,15228,15229,15233,15235,15236,15242,15243,15244,15246,15247,15248,15255,15257,15258,15261,15263,15266,15268,15270,15271,15276,15277,15278,15281,15282,15285,15286,15287,15289,15290,15291,15293,15296,15299,15300,15301,15302,15304,15307,15309,15312,15314,15315,15316,15317,15319,15320,15322,15323,15325,15326,15328,15329,15330,15331,15333,15335,15336,15337,15338,15339,15340,15341,15343,15345,15346,15347,15348,15349,15350,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> attempted77={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12304,12305,12306,12307,12308,12309,12310,12311,12312,12313,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12324,12325,12326,12327,12328,12329,12330,12331,12332,12333,12334,12335,12336,12337,12338,12339,12340,12341,12342,12343,12344,12345,12346,12347,12348,12349,12350,12351,12352,12353,12354,12355,12356,12357,12358,12359,12360,12361,12362,12363,12364,12366,12367,12368,12369,12370,12371,12372,12373,12374,12375,12376,12377,12378,12379,12380,12381,12382,12383,12384,12385,12386,12387,12388,12389,12390,12391,12392,12393,12394,12395,12396,12397,12398,12400,12401,12402,12403,12404,12405,12406,12407,12408,12409,12410,12411,12412,12413,12414,12415,12416,12417,12418,12419,12420,12421,12422,12423,12424,12425,12426,12427,12428,12429,12430,12431,12432,12433,12435,12436,12437,12438,12439,12440,12441,12442,12443,12444,12445,12446,12447,12449,12450,12451,12452,12453,12454,12455,12456,12457,12458,12459,12460,12461,12462,12464,12465,12466,12467,12468,12469,12470,12471,12472,12473,12474,12475,12476,12478,12479,12480,12481,12483,12484,12485,12486,12487,12488,12489,12491,12492,12493,12495,12496,12497,12498,12499,12500,12501,12502,12503,12504,12505,12506,12507,12508,12509,12511,12512,12513,12514,12515,12516,12517,12518,12519,12520,12521,12523,12524,12525,12526,12527,12529,12530,12531,12533,12534,12535,12536,12537,12538,12539,12540,12541,12543,12544,12545,12546,12547,12548,12549,12550,12551,12552,12553,12554,12555,12556,12557,12558,12562,12564,12565,12566,12567,12568,12569,12570,12571,12572,12573,12575,12576,12577,12578,12580,12582,12583,12584,12585,12586,12588,12589,12590,12591,12592,12594,12595,12596,12597,12598,12600,12601,12602,12603,12604,12605,12606,12608,12609,12610,12612,12613,12614,12615,12616,12617,12618,12619,12620,12621,12622,12623,12624,12625,12627,12630,12631,12632,12634,12635,12636,12638,12640,12642,12643,12644,12645,12648,12649,12650,12652,12653,12654,12656,12657,12658,12660,12662,12663,12664,12665,12666,12667,12669,12670,12672,12673,12674,12675,12677,12678,12680,12682,12683,12684,12686,12687,12688,12690,12692,12693,12696,12697,12699,12700,12702,12703,12704,12705,12706,12708,12710,12711,12712,12714,12715,12716,12717,12718,12722,12724,12725,12726,12728,12729,12730,12732,12734,12735,12736,12737,12738,12740,12742,12744,12745,12749,12750,12752,12754,12755,12756,12758,12760,12762,12763,12764,12765,12768,12769,12770,12772,12774,12776,12777,12780,12782,12783,12784,12785,12787,12788,12790,12791,12792,12794,12795,12798,12802,12804,12805,12808,12810,12812,12813,12814,12816,12817,12820,12822,12823,12824,12825,12826,12830,12831,12832,12834,12835,12836,12837,12838,12840,12842,12843,12844,12846,12847,12850,12852,12855,12856,12857,12859,12860,12863,12864,12865,12866,12870,12872,12874,12875,12876,12878,12882,12884,12885,12888,12889,12890,12892,12895,12896,12898,12900,12902,12904,12909,12910,12912,12914,12915,12916,12918,12922,12924,12925,12928,12930,12932,12933,12936,12940,12942,12944,12945,12949,12950,12951,12952,12954,12955,12958,12962,12965,12967,12968,12970,12972,12974,12976,12980,12982,12983,12984,12985,12990,12991,12992,12994,12998,13000,13002,13003,13004,13010,13012,13017,13020,13022,13023,13024,13026,13030,13032,13038,13042,13044,13047,13048,13050,13052,13056,13057,13060,13062,13063,13064,13070,13072,13075,13076,13078,13082,13090,13092,13096,13100,13104,13105,13110,13112,13114,13118,13122,13125,13128,13132,13134,13140,13143,13144,13151,13152,13154,13158,13162,13164,13170,13172,13177,13180,13183,13184,13186,13190,13192,13202,13210,13212,13216,13220,13224,13230,13234,13236,13242,13245,13252,13256,13260,13262,13264,13270,13272,13276,13278,13282,13288,13292,13302,13304,13310,13311,13312,13314,13318,13328,13330,13332,13344,13350,13352,13362,13364,13370,13372,13380,13384,13390,13392,13398,13402,13412,13416,13420,13423,13424,13432,13436,13442,13452,13462,13464,13472,13474,13478,13482,13488,13490,13492,13496,13500,13503,13504,13510,13512,13514,13522,13530,13532,13543,13544,13550,13558,13562,13564,13572,13576,13580,13584,13586,13590,13592,13596,13602,13612,13616,13622,13624,13630,13632,13636,13638,13645,13648,13652,13660,13664,13670,13672,13674,13678,13682,13688,13690,13692,13702,13704,13710,13711,13712,13718,13722,13724,13730,13732,13737,13740,13744,13746,13750,13752,13762,13772,13776,13780,13782,13784,13790,13792,13796,13798,13802,13810,13812,13816,13820,13824,13830,13832,13834,13838,13842,13848,13852,13863,13864,13871,13872,13874,13878,13882,13884,13890,13892,13900,13904,13906,13910,13912,13922,13932,13936,13940,13944,13950,13956,13962,13965,13972,13976,13980,13982,13984,13990,13992,13996,13998,14002,14007,14008,14012,14024,14030,14031,14032,14034,14038,14048,14050,14052,14064,14070,14072,14082,14084,14090,14092,14100,14104,14110,14112,14118,14122,14132,14136,14140,14143,14144,14152,14156,14162,14172,14182,14184,14192,14194,14198,14202,14208,14210,14212,14216,14220,14223,14224,14230,14232,14234,14242,14250,14252,14264,14270,14278,14282,14284,14292,14296,14300,14304,14306,14310,14312,14316,14322,14332,14336,14342,14344,14350,14352,14354,14356,14358,14368,14372,14380,14384,14390,14392,14394,14398,14402,14407,14408,14410,14412,14422,14423,14424,14430,14431,14432,14438,14442,14444,14450,14452,14456,14457,14460,14463,14464,14466,14470,14472,14474,14482,14483,14487,14492,14496,14500,14502,14503,14504,14510,14512,14516,14518,14522,14524,14530,14532,14533,14536,14540,14542,14544,14550,14552,14554,14555,14558,14562,14568,14570,14572,14576,14582,14583,14584,14585,14590,14591,14592,14594,14598,14602,14604,14605,14610,14612,14614,14616,14620,14623,14624,14626,14630,14632,14634,14635,14638,14640,14642,14643,14644,14648,14652,14656,14657,14660,14662,14663,14664,14666,14670,14672,14674,14675,14676,14678,14682,14684,14685,14688,14690,14692,14696,14700,14702,14704,14705,14710,14712,14714,14715,14716,14718,14722,14725,14728,14729,14730,14732,14734,14736,14738,14740,14742,14744,14745,14750,14751,14752,14754,14758,14762,14764,14765,14767,14768,14770,14772,14774,14776,14777,14780,14782,14784,14786,14788,14790,14791,14792,14794,14795,14798,14801,14802,14803,14804,14808,14810,14812,14815,14816,14817,14820,14822,14823,14824,14825,14826,14830,14832,14834,14835,14836,14838,14840,14842,14843,14844,14845,14846,14849,14850,14852,14853,14854,14856,14860,14862,14863,14864,14870,14872,14874,14875,14876,14878,14882,14884,14885,14887,14888,14889,14890,14892,14893,14894,14896,14897,14898,14900,14902,14904,14905,14906,14908,14910,14911,14912,14914,14915,14917,14918,14921,14922,14924,14925,14926,14928,14930,14932,14934,14935,14936,14937,14939,14940,14942,14943,14944,14945,14946,14948,14950,14951,14952,14954,14955,14956,14958,14960,14961,14962,14963,14964,14965,14968,14969,14970,14972,14974,14976,14977,14978,14980,14982,14983,14984,14985,14986,14987,14989,14990,14992,14994,14995,14996,14998,15000,15002,15003,15004,15005,15007,15008,15010,15012,15013,15014,15016,15017,15018,15020,15022,15023,15024,15025,15026,15028,15030,15031,15032,15034,15035,15036,15037,15038,15041,15042,15044,15045,15046,15048,15049,15050,15052,15053,15054,15055,15056,15057,15058,15059,15060,15062,15063,15064,15065,15066,15068,15070,15071,15072,15074,15075,15076,15078,15079,15080,15081,15082,15083,15084,15085,15086,15087,15088,15089,15090,15092,15094,15095,15096,15097,15098,15100,15102,15103,15104,15105,15106,15107,15108,15109,15110,15111,15112,15113,15114,15115,15116,15119,15120,15121,15122,15123,15124,15126,15127,15128,15129,15130,15131,15132,15133,15134,15135,15136,15138,15140,15141,15142,15143,15144,15145,15146,15148,15149,15151,15152,15153,15154,15155,15157,15158,15159,15160,15161,15162,15163,15164,15165,15167,15168,15169,15170,15171,15172,15174,15175,15176,15177,15178,15179,15180,15181,15183,15185,15186,15188,15189,15190,15191,15192,15193,15194,15195,15196,15197,15198,15199,15200,15201,15202,15204,15205,15206,15207,15208,15209,15210,15212,15213,15214,15215,15216,15217,15218,15219,15220,15221,15222,15223,15224,15225,15226,15227,15228,15229,15230,15231,15232,15233,15234,15235,15236,15237,15238,15240,15242,15243,15244,15245,15246,15247,15248,15249,15250,15251,15253,15254,15255,15256,15257,15258,15259,15260,15261,15262,15263,15264,15265,15266,15267,15268,15269,15270,15271,15272,15274,15275,15276,15277,15278,15279,15280,15281,15282,15283,15285,15286,15287,15288,15289,15290,15291,15292,15293,15294,15295,15296,15297,15298,15299,15300,15301,15302,15303,15304,15305,15306,15307,15308,15309,15310,15311,15312,15313,15314,15315,15316,15317,15318,15319,15320,15321,15322,15323,15324,15325,15326,15327,15328,15329,15330,15331,15332,15333,15334,15335,15336,15337,15338,15339,15340,15341,15342,15343,15344,15345,15346,15347,15348,15349,15350,15351,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> exhausted77={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12305,12306,12307,12308,12309,12310,12311,12312,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12325,12326,12328,12329,12330,12331,12332,12333,12334,12336,12338,12339,12341,12342,12343,12345,12346,12349,12350,12351,12352,12354,12355,12356,12357,12359,12360,12363,12367,12368,12369,12370,12371,12373,12375,12376,12378,12379,12380,12382,12383,12385,12386,12389,12391,12392,12393,12394,12395,12396,12398,12400,12402,12405,12406,12407,12409,12411,12414,12415,12416,12417,12419,12423,12426,12427,12428,12429,12431,12432,12433,12436,12439,12440,12442,12443,12444,12446,12447,12450,12451,12452,12453,12456,12458,12459,12460,12461,12464,12467,12468,12469,12470,12471,12472,12473,12474,12475,12476,12479,12484,12485,12486,12488,12489,12493,12495,12496,12498,12499,12500,12503,12504,12505,12507,12511,12512,12513,12515,12517,12518,12520,12523,12524,12526,12530,12533,12534,12535,12536,12538,12539,12540,12541,12544,12545,12546,12547,12548,12550,12551,12553,12555,12558,12562,12565,12567,12569,12571,12573,12575,12577,12583,12588,12589,12591,12592,12595,12597,12598,12601,12605,12610,12612,12613,12615,12617,12619,12621,12623,12625,12627,12630,12631,12635,12643,12645,12649,12653,12660,12663,12665,12667,12670,12673,12674,12678,12682,12683,12687,12693,12697,12699,12702,12703,12711,12715,12717,12729,12732,12735,12737,12745,12749,12750,12755,12763,12765,12783,12787,12791,12805,12813,12817,12823,12831,12835,12847,12855,12857,12859,12865,12875,12885,12889,12895,12896,12909,12915,12925,12933,12949,12951,12955,12967,12982,12983,12990,12991,13002,13003,13017,13023,13047,13063,13075,13105,13125,13143,13177,13183,13245,13260,13311,13402,13423,13503,13504,13543,13645,13863,13904,13965,14031,14143,14152,14212,14224,14270,14332,14372,14407,14423,14431,14452,14463,14470,14483,14503,14533,14550,14555,14583,14585,14605,14612,14614,14623,14632,14635,14652,14657,14662,14663,14675,14685,14702,14704,14725,14751,14754,14765,14767,14777,14791,14795,14803,14815,14823,14825,14826,14830,14843,14845,14853,14863,14875,14887,14893,14897,14902,14911,14915,14917,14925,14932,14935,14943,14945,14950,14951,14956,14961,14963,14965,14974,14977,14983,14984,14987,14989,14995,14998,15004,15005,15007,15013,15017,15023,15025,15026,15031,15035,15037,15041,15045,15052,15055,15059,15063,15065,15070,15071,15075,15076,15078,15083,15085,15087,15089,15094,15097,15100,15103,15104,15107,15109,15111,15115,15116,15121,15122,15123,15124,15126,15131,15135,15140,15141,15143,15144,15146,15148,15149,15152,15154,15159,15161,15162,15167,15168,15170,15172,15174,15176,15178,15180,15188,15189,15190,15192,15193,15197,15199,15201,15205,15208,15210,15215,15217,15218,15219,15222,15223,15228,15229,15233,15235,15236,15242,15243,15244,15246,15247,15248,15255,15257,15258,15261,15263,15266,15268,15270,15271,15276,15277,15278,15281,15282,15285,15286,15287,15289,15290,15291,15293,15296,15299,15300,15301,15302,15304,15307,15309,15312,15313,15314,15315,15316,15317,15319,15320,15322,15323,15325,15326,15328,15329,15330,15331,15333,15335,15336,15337,15338,15339,15340,15341,15343,15345,15346,15347,15348,15349,15350,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> attempted78={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12304,12305,12306,12307,12308,12309,12310,12311,12312,12313,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12324,12325,12326,12327,12328,12329,12330,12331,12332,12333,12334,12335,12336,12337,12338,12339,12340,12341,12342,12343,12344,12345,12346,12347,12348,12349,12350,12351,12352,12353,12354,12355,12356,12357,12358,12359,12360,12361,12362,12363,12364,12366,12367,12368,12369,12370,12371,12372,12373,12374,12375,12376,12377,12378,12379,12380,12381,12382,12383,12384,12385,12386,12387,12388,12389,12390,12391,12392,12393,12394,12395,12396,12397,12398,12400,12401,12402,12403,12404,12405,12406,12407,12408,12409,12410,12411,12412,12413,12414,12415,12416,12417,12418,12419,12420,12421,12422,12423,12424,12425,12426,12427,12428,12429,12430,12431,12432,12433,12435,12436,12437,12438,12439,12440,12441,12442,12443,12444,12445,12446,12447,12449,12450,12451,12452,12453,12454,12455,12456,12457,12458,12459,12460,12461,12462,12464,12465,12466,12467,12468,12469,12470,12471,12472,12473,12474,12475,12476,12478,12479,12480,12481,12483,12484,12485,12486,12487,12488,12489,12491,12492,12493,12495,12496,12497,12498,12499,12500,12501,12502,12503,12504,12505,12506,12507,12508,12509,12511,12512,12513,12514,12515,12516,12517,12518,12519,12520,12521,12523,12524,12525,12526,12527,12529,12530,12531,12533,12534,12535,12536,12537,12538,12539,12540,12541,12543,12544,12545,12546,12547,12548,12549,12550,12551,12552,12553,12554,12555,12556,12557,12558,12562,12564,12565,12566,12567,12568,12569,12570,12571,12572,12573,12575,12576,12577,12578,12580,12582,12583,12584,12585,12586,12588,12589,12590,12591,12592,12594,12595,12596,12597,12598,12600,12601,12602,12603,12604,12605,12606,12608,12609,12610,12612,12613,12614,12615,12616,12617,12618,12619,12620,12621,12622,12623,12624,12625,12626,12627,12630,12631,12632,12634,12635,12636,12638,12639,12640,12641,12642,12643,12644,12645,12648,12649,12650,12652,12653,12654,12656,12657,12658,12660,12662,12663,12664,12665,12666,12667,12669,12670,12671,12672,12673,12674,12675,12677,12678,12680,12682,12683,12684,12686,12687,12688,12690,12692,12693,12694,12696,12697,12699,12700,12702,12703,12704,12705,12706,12708,12710,12711,12712,12714,12715,12716,12717,12718,12722,12723,12724,12725,12726,12728,12729,12730,12732,12734,12735,12736,12737,12738,12740,12742,12743,12744,12745,12749,12750,12752,12754,12755,12756,12758,12760,12762,12763,12764,12765,12768,12769,12770,12772,12773,12774,12776,12777,12780,12782,12783,12784,12785,12787,12788,12790,12791,12792,12794,12795,12796,12798,12802,12804,12805,12808,12810,12812,12813,12814,12816,12817,12820,12822,12823,12824,12825,12826,12827,12828,12830,12831,12832,12834,12835,12836,12837,12838,12840,12842,12843,12844,12845,12846,12847,12850,12852,12855,12856,12857,12859,12860,12863,12864,12865,12866,12870,12872,12874,12875,12876,12878,12882,12884,12885,12888,12889,12890,12892,12893,12895,12896,12897,12898,12900,12902,12904,12909,12910,12912,12914,12915,12916,12918,12922,12924,12925,12928,12929,12930,12932,12933,12936,12937,12940,12942,12944,12945,12949,12950,12951,12952,12954,12955,12958,12962,12965,12967,12968,12970,12972,12974,12976,12980,12982,12983,12984,12985,12990,12991,12992,12994,12998,13000,13002,13003,13004,13010,13012,13017,13020,13022,13023,13024,13026,13030,13032,13038,13042,13044,13047,13048,13050,13052,13056,13057,13060,13062,13063,13064,13070,13072,13074,13075,13076,13078,13082,13090,13092,13096,13100,13104,13105,13110,13112,13114,13115,13118,13122,13125,13128,13132,13134,13140,13142,13143,13144,13150,13151,13152,13154,13158,13162,13164,13170,13172,13177,13180,13182,13183,13184,13186,13190,13192,13194,13195,13202,13210,13212,13216,13217,13220,13224,13230,13232,13234,13236,13238,13242,13245,13252,13256,13260,13262,13264,13270,13272,13276,13278,13282,13288,13290,13292,13296,13302,13304,13310,13311,13312,13314,13318,13322,13328,13330,13332,13340,13344,13350,13352,13362,13364,13370,13372,13380,13384,13390,13392,13398,13402,13412,13416,13420,13422,13423,13424,13430,13432,13435,13436,13442,13452,13462,13464,13470,13472,13474,13478,13482,13488,13490,13492,13496,13500,13503,13504,13510,13512,13514,13522,13524,13530,13532,13537,13543,13544,13550,13558,13562,13564,13572,13576,13577,13580,13584,13586,13590,13592,13596,13598,13602,13612,13616,13622,13624,13630,13632,13636,13638,13642,13645,13648,13650,13652,13656,13660,13664,13670,13672,13674,13678,13682,13688,13690,13692,13700,13702,13704,13710,13711,13712,13718,13722,13724,13730,13732,13737,13740,13744,13746,13750,13752,13762,13772,13776,13780,13782,13784,13790,13792,13796,13798,13802,13810,13812,13816,13820,13824,13830,13832,13834,13835,13838,13842,13848,13852,13863,13864,13870,13871,13872,13874,13878,13882,13884,13890,13892,13897,13900,13904,13906,13910,13912,13922,13932,13936,13937,13940,13944,13950,13952,13956,13958,13962,13965,13972,13976,13980,13982,13984,13990,13992,13996,13998,14002,14007,14008,14010,14012,14016,14024,14030,14031,14032,14034,14038,14042,14048,14050,14052,14060,14064,14070,14072,14082,14084,14090,14092,14100,14104,14110,14112,14118,14122,14132,14136,14140,14142,14143,14144,14150,14152,14155,14156,14162,14172,14182,14184,14190,14192,14194,14198,14202,14208,14210,14212,14216,14220,14223,14224,14230,14232,14234,14242,14244,14250,14252,14257,14264,14270,14278,14282,14284,14292,14296,14297,14300,14304,14306,14310,14312,14316,14318,14322,14332,14336,14342,14344,14350,14352,14354,14356,14358,14362,14368,14370,14372,14376,14380,14384,14390,14392,14394,14398,14402,14407,14408,14410,14412,14417,14420,14422,14423,14424,14430,14431,14432,14438,14442,14444,14450,14452,14456,14457,14460,14463,14464,14466,14470,14472,14474,14482,14483,14487,14490,14492,14496,14500,14502,14503,14504,14510,14512,14514,14516,14518,14522,14524,14530,14532,14533,14536,14540,14542,14544,14546,14550,14552,14554,14555,14558,14562,14568,14570,14572,14575,14576,14582,14583,14584,14585,14590,14591,14592,14594,14598,14602,14604,14605,14610,14612,14614,14616,14617,14620,14623,14624,14626,14630,14632,14634,14635,14638,14640,14642,14643,14644,14648,14652,14656,14657,14660,14662,14663,14664,14666,14670,14672,14674,14675,14676,14677,14678,14682,14684,14685,14688,14690,14692,14693,14696,14697,14700,14702,14704,14705,14710,14712,14714,14715,14716,14718,14722,14725,14728,14729,14730,14732,14734,14736,14737,14738,14740,14742,14744,14745,14750,14751,14752,14754,14758,14762,14764,14765,14767,14768,14770,14772,14774,14776,14777,14780,14782,14784,14785,14786,14788,14790,14791,14792,14794,14795,14798,14801,14802,14803,14804,14808,14810,14812,14815,14816,14817,14820,14822,14823,14824,14825,14826,14830,14832,14834,14835,14836,14838,14840,14842,14843,14844,14845,14846,14849,14850,14852,14853,14854,14856,14860,14862,14863,14864,14865,14870,14872,14874,14875,14876,14878,14882,14884,14885,14887,14888,14889,14890,14892,14893,14894,14896,14897,14898,14900,14902,14903,14904,14905,14906,14908,14910,14911,14912,14914,14915,14917,14918,14921,14922,14924,14925,14926,14928,14930,14932,14934,14935,14936,14937,14939,14940,14942,14943,14944,14945,14946,14948,14950,14951,14952,14954,14955,14956,14958,14960,14961,14962,14963,14964,14965,14968,14969,14970,14972,14974,14975,14976,14977,14978,14980,14982,14983,14984,14985,14986,14987,14989,14990,14991,14992,14994,14995,14996,14998,15000,15002,15003,15004,15005,15007,15008,15009,15010,15012,15013,15014,15016,15017,15018,15020,15022,15023,15024,15025,15026,15027,15028,15030,15031,15032,15034,15035,15036,15037,15038,15041,15042,15044,15045,15046,15048,15049,15050,15052,15053,15054,15055,15056,15057,15058,15059,15060,15062,15063,15064,15065,15066,15068,15070,15071,15072,15074,15075,15076,15077,15078,15079,15080,15081,15082,15083,15084,15085,15086,15087,15088,15089,15090,15092,15093,15094,15095,15096,15097,15098,15100,15102,15103,15104,15105,15106,15107,15108,15109,15110,15111,15112,15113,15114,15115,15116,15119,15120,15121,15122,15123,15124,15125,15126,15127,15128,15129,15130,15131,15132,15133,15134,15135,15136,15138,15140,15141,15142,15143,15144,15145,15146,15148,15149,15151,15152,15153,15154,15155,15157,15158,15159,15160,15161,15162,15163,15164,15165,15167,15168,15169,15170,15171,15172,15174,15175,15176,15177,15178,15179,15180,15181,15183,15185,15186,15188,15189,15190,15191,15192,15193,15194,15195,15196,15197,15198,15199,15200,15201,15202,15204,15205,15206,15207,15208,15209,15210,15212,15213,15214,15215,15216,15217,15218,15219,15220,15221,15222,15223,15224,15225,15226,15227,15228,15229,15230,15231,15232,15233,15234,15235,15236,15237,15238,15239,15240,15242,15243,15244,15245,15246,15247,15248,15249,15250,15251,15253,15254,15255,15256,15257,15258,15259,15260,15261,15262,15263,15264,15265,15266,15267,15268,15269,15270,15271,15272,15274,15275,15276,15277,15278,15279,15280,15281,15282,15283,15285,15286,15287,15288,15289,15290,15291,15292,15293,15294,15295,15296,15297,15298,15299,15300,15301,15302,15303,15304,15305,15306,15307,15308,15309,15310,15311,15312,15313,15314,15315,15316,15317,15318,15319,15320,15321,15322,15323,15324,15325,15326,15327,15328,15329,15330,15331,15332,15333,15334,15335,15336,15337,15338,15339,15340,15341,15342,15343,15344,15345,15346,15347,15348,15349,15350,15351,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> exhausted78={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12305,12306,12307,12308,12309,12310,12311,12312,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12325,12326,12328,12329,12330,12331,12332,12333,12334,12336,12338,12339,12341,12342,12343,12345,12346,12349,12350,12351,12352,12354,12355,12356,12357,12359,12360,12363,12367,12368,12369,12370,12371,12373,12375,12376,12378,12379,12380,12382,12383,12385,12386,12389,12391,12392,12393,12394,12395,12396,12398,12400,12402,12405,12406,12407,12409,12411,12414,12415,12416,12417,12419,12423,12426,12427,12428,12429,12431,12432,12433,12436,12439,12440,12442,12443,12444,12446,12447,12450,12451,12452,12453,12456,12458,12459,12460,12461,12464,12467,12468,12469,12470,12471,12472,12473,12474,12475,12476,12479,12484,12485,12486,12488,12489,12493,12495,12496,12498,12499,12500,12503,12504,12505,12507,12511,12512,12513,12515,12517,12518,12520,12523,12524,12526,12530,12533,12534,12535,12536,12538,12539,12540,12541,12544,12545,12546,12547,12548,12550,12551,12553,12555,12558,12562,12565,12567,12569,12571,12573,12575,12577,12583,12588,12589,12591,12592,12595,12597,12598,12601,12605,12610,12612,12613,12615,12617,12619,12621,12623,12625,12627,12630,12631,12635,12639,12641,12643,12645,12649,12653,12660,12663,12665,12667,12670,12671,12673,12674,12678,12682,12683,12687,12693,12697,12699,12702,12703,12711,12715,12717,12729,12732,12735,12737,12743,12745,12749,12750,12755,12763,12765,12783,12787,12791,12805,12813,12817,12823,12827,12831,12835,12847,12855,12857,12859,12865,12875,12885,12889,12895,12896,12909,12915,12925,12933,12949,12951,12955,12967,12982,12983,12990,12991,13002,13003,13017,13023,13047,13063,13075,13105,13115,13125,13143,13177,13183,13245,13260,13311,13402,13423,13435,13503,13504,13543,13645,13835,13863,13904,13965,14031,14143,14152,14155,14212,14224,14270,14297,14332,14372,14407,14423,14431,14452,14463,14470,14483,14503,14533,14550,14555,14575,14583,14585,14605,14612,14614,14623,14632,14635,14652,14657,14662,14663,14675,14677,14685,14702,14704,14725,14751,14754,14765,14767,14777,14791,14795,14803,14815,14823,14825,14826,14830,14843,14845,14853,14863,14875,14887,14893,14897,14902,14903,14911,14915,14917,14925,14932,14935,14943,14945,14950,14951,14956,14961,14963,14965,14974,14977,14983,14984,14987,14989,14991,14995,14998,15004,15005,15007,15013,15017,15023,15025,15026,15031,15035,15037,15041,15045,15052,15055,15059,15063,15065,15070,15071,15075,15076,15078,15083,15085,15087,15089,15093,15094,15097,15100,15103,15104,15107,15109,15111,15115,15116,15121,15122,15123,15124,15126,15131,15135,15140,15141,15143,15144,15146,15148,15149,15152,15154,15159,15161,15162,15167,15168,15170,15172,15174,15176,15178,15180,15188,15189,15190,15192,15193,15197,15199,15201,15205,15208,15210,15215,15217,15218,15219,15222,15223,15228,15229,15233,15235,15236,15239,15242,15243,15244,15246,15247,15248,15255,15257,15258,15261,15263,15266,15268,15270,15271,15276,15277,15278,15281,15282,15285,15286,15287,15289,15290,15291,15293,15296,15299,15300,15301,15302,15304,15307,15309,15312,15313,15314,15315,15316,15317,15319,15320,15322,15323,15325,15326,15328,15329,15330,15331,15333,15335,15336,15337,15338,15339,15340,15341,15343,15345,15346,15347,15348,15349,15350,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::map<int,int> deep78={{13422,38},{13598,37},{13656,37},{14060,42},{14150,37},{14257,38},{14697,38},{15027,37}};
            const std::set<int> attempted79={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12304,12305,12306,12307,12308,12309,12310,12311,12312,12313,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12324,12325,12326,12327,12328,12329,12330,12331,12332,12333,12334,12335,12336,12337,12338,12339,12340,12341,12342,12343,12344,12345,12346,12347,12348,12349,12350,12351,12352,12353,12354,12355,12356,12357,12358,12359,12360,12361,12362,12363,12364,12365,12366,12367,12368,12369,12370,12371,12372,12373,12374,12375,12376,12377,12378,12379,12380,12381,12382,12383,12384,12385,12386,12387,12388,12389,12390,12391,12392,12393,12394,12395,12396,12397,12398,12400,12401,12402,12403,12404,12405,12406,12407,12408,12409,12410,12411,12412,12413,12414,12415,12416,12417,12418,12419,12420,12421,12422,12423,12424,12425,12426,12427,12428,12429,12430,12431,12432,12433,12435,12436,12437,12438,12439,12440,12441,12442,12443,12444,12445,12446,12447,12449,12450,12451,12452,12453,12454,12455,12456,12457,12458,12459,12460,12461,12462,12463,12464,12465,12466,12467,12468,12469,12470,12471,12472,12473,12474,12475,12476,12478,12479,12480,12481,12482,12483,12484,12485,12486,12487,12488,12489,12491,12492,12493,12495,12496,12497,12498,12499,12500,12501,12502,12503,12504,12505,12506,12507,12508,12509,12510,12511,12512,12513,12514,12515,12516,12517,12518,12519,12520,12521,12523,12524,12525,12526,12527,12528,12529,12530,12531,12533,12534,12535,12536,12537,12538,12539,12540,12541,12543,12544,12545,12546,12547,12548,12549,12550,12551,12552,12553,12554,12555,12556,12557,12558,12562,12563,12564,12565,12566,12567,12568,12569,12570,12571,12572,12573,12574,12575,12576,12577,12578,12579,12580,12582,12583,12584,12585,12586,12588,12589,12590,12591,12592,12594,12595,12596,12597,12598,12600,12601,12602,12603,12604,12605,12606,12608,12609,12610,12612,12613,12614,12615,12616,12617,12618,12619,12620,12621,12622,12623,12624,12625,12626,12627,12628,12630,12631,12632,12634,12635,12636,12638,12639,12640,12641,12642,12643,12644,12645,12648,12649,12650,12652,12653,12654,12656,12657,12658,12660,12662,12663,12664,12665,12666,12667,12669,12670,12671,12672,12673,12674,12675,12676,12677,12678,12680,12682,12683,12684,12685,12686,12687,12688,12690,12692,12693,12694,12696,12697,12699,12700,12702,12703,12704,12705,12706,12708,12710,12711,12712,12714,12715,12716,12717,12718,12721,12722,12723,12724,12725,12726,12728,12729,12730,12732,12733,12734,12735,12736,12737,12738,12740,12742,12743,12744,12745,12749,12750,12752,12754,12755,12756,12758,12760,12762,12763,12764,12765,12768,12769,12770,12772,12773,12774,12776,12777,12778,12780,12782,12783,12784,12785,12787,12788,12789,12790,12791,12792,12794,12795,12796,12798,12802,12804,12805,12808,12810,12812,12813,12814,12816,12817,12820,12822,12823,12824,12825,12826,12827,12828,12830,12831,12832,12834,12835,12836,12837,12838,12840,12842,12843,12844,12845,12846,12847,12850,12852,12855,12856,12857,12859,12860,12862,12863,12864,12865,12866,12870,12872,12874,12875,12876,12878,12882,12884,12885,12888,12889,12890,12892,12893,12894,12895,12896,12897,12898,12900,12902,12903,12904,12909,12910,12912,12914,12915,12916,12918,12922,12924,12925,12928,12929,12930,12932,12933,12936,12937,12940,12942,12944,12945,12946,12948,12949,12950,12951,12952,12954,12955,12958,12961,12962,12965,12967,12968,12970,12972,12974,12976,12980,12982,12983,12984,12985,12990,12991,12992,12994,12996,12998,13000,13002,13003,13004,13005,13010,13012,13014,13016,13017,13020,13022,13023,13024,13026,13030,13032,13035,13038,13042,13044,13047,13048,13050,13052,13056,13057,13060,13062,13063,13064,13070,13072,13074,13075,13076,13078,13082,13084,13085,13090,13092,13096,13100,13102,13104,13105,13110,13112,13114,13115,13116,13118,13122,13124,13125,13128,13130,13132,13134,13140,13142,13143,13144,13147,13150,13151,13152,13154,13158,13162,13164,13170,13172,13177,13180,13182,13183,13184,13186,13190,13192,13194,13195,13202,13204,13206,13210,13212,13216,13217,13220,13224,13230,13232,13234,13236,13238,13242,13245,13249,13250,13252,13256,13260,13262,13264,13269,13270,13272,13276,13278,13282,13288,13290,13292,13296,13302,13304,13310,13311,13312,13314,13318,13322,13328,13330,13332,13336,13340,13344,13350,13352,13354,13358,13362,13364,13370,13372,13380,13384,13390,13392,13394,13398,13402,13404,13412,13416,13420,13422,13423,13424,13430,13432,13435,13436,13438,13442,13452,13456,13460,13462,13464,13470,13472,13474,13478,13482,13488,13490,13492,13496,13500,13503,13504,13505,13510,13512,13514,13522,13524,13525,13530,13532,13537,13540,13543,13544,13550,13552,13558,13562,13564,13570,13572,13576,13577,13580,13584,13586,13590,13592,13596,13598,13602,13612,13616,13622,13624,13630,13632,13634,13636,13638,13642,13645,13648,13650,13652,13656,13660,13664,13670,13672,13674,13678,13682,13688,13690,13692,13700,13702,13704,13710,13711,13712,13714,13718,13722,13724,13730,13732,13736,13737,13740,13743,13744,13746,13750,13752,13762,13770,13772,13776,13780,13782,13784,13790,13792,13796,13798,13802,13804,13810,13812,13816,13820,13822,13824,13825,13830,13832,13834,13835,13838,13842,13845,13848,13850,13852,13862,13863,13864,13870,13871,13872,13874,13878,13882,13884,13890,13892,13897,13900,13904,13906,13910,13912,13914,13922,13924,13932,13936,13937,13940,13943,13944,13950,13952,13954,13956,13958,13962,13965,13970,13972,13976,13980,13982,13984,13990,13992,13995,13996,13998,14002,14007,14008,14010,14012,14016,14022,14024,14030,14031,14032,14034,14038,14042,14048,14050,14052,14060,14064,14070,14072,14078,14082,14084,14090,14092,14100,14104,14110,14112,14114,14118,14122,14124,14132,14136,14140,14142,14143,14144,14150,14152,14155,14156,14158,14162,14172,14176,14180,14182,14184,14190,14192,14194,14198,14202,14208,14210,14212,14216,14220,14223,14224,14225,14230,14232,14234,14242,14244,14245,14250,14252,14257,14260,14264,14270,14272,14278,14282,14284,14290,14292,14296,14297,14300,14304,14306,14310,14312,14316,14318,14322,14330,14332,14336,14342,14344,14350,14352,14354,14356,14358,14362,14368,14370,14372,14374,14376,14380,14384,14390,14392,14394,14398,14402,14407,14408,14410,14412,14417,14420,14422,14423,14424,14430,14431,14432,14434,14438,14442,14444,14450,14452,14456,14457,14460,14462,14463,14464,14465,14466,14470,14472,14474,14476,14480,14482,14483,14485,14487,14490,14492,14496,14500,14502,14503,14504,14510,14512,14514,14516,14518,14522,14524,14528,14530,14532,14533,14536,14537,14540,14542,14544,14545,14546,14550,14552,14554,14555,14558,14562,14564,14565,14568,14570,14572,14575,14576,14582,14583,14584,14585,14590,14591,14592,14594,14598,14602,14604,14605,14610,14612,14614,14616,14617,14620,14623,14624,14626,14630,14632,14634,14635,14638,14640,14642,14643,14644,14648,14652,14656,14657,14660,14662,14663,14664,14666,14670,14671,14672,14674,14675,14676,14677,14678,14682,14684,14685,14686,14688,14690,14692,14693,14696,14697,14700,14702,14704,14705,14710,14712,14714,14715,14716,14718,14722,14725,14728,14729,14730,14732,14734,14736,14737,14738,14740,14742,14743,14744,14745,14748,14750,14751,14752,14754,14758,14762,14764,14765,14767,14768,14770,14772,14773,14774,14776,14777,14780,14782,14783,14784,14785,14786,14788,14790,14791,14792,14794,14795,14798,14800,14801,14802,14803,14804,14805,14806,14808,14810,14812,14815,14816,14817,14820,14822,14823,14824,14825,14826,14830,14832,14834,14835,14836,14838,14840,14842,14843,14844,14845,14846,14848,14849,14850,14852,14853,14854,14856,14857,14858,14860,14862,14863,14864,14865,14866,14870,14872,14874,14875,14876,14878,14882,14884,14885,14887,14888,14889,14890,14892,14893,14894,14895,14896,14897,14898,14900,14902,14903,14904,14905,14906,14908,14910,14911,14912,14914,14915,14917,14918,14921,14922,14924,14925,14926,14928,14930,14932,14934,14935,14936,14937,14939,14940,14942,14943,14944,14945,14946,14948,14950,14951,14952,14954,14955,14956,14958,14960,14961,14962,14963,14964,14965,14968,14969,14970,14972,14974,14975,14976,14977,14978,14980,14982,14983,14984,14985,14986,14987,14989,14990,14991,14992,14993,14994,14995,14996,14997,14998,15000,15002,15003,15004,15005,15006,15007,15008,15009,15010,15012,15013,15014,15016,15017,15018,15020,15022,15023,15024,15025,15026,15027,15028,15030,15031,15032,15034,15035,15036,15037,15038,15041,15042,15044,15045,15046,15047,15048,15049,15050,15052,15053,15054,15055,15056,15057,15058,15059,15060,15061,15062,15063,15064,15065,15066,15068,15070,15071,15072,15074,15075,15076,15077,15078,15079,15080,15081,15082,15083,15084,15085,15086,15087,15088,15089,15090,15092,15093,15094,15095,15096,15097,15098,15100,15102,15103,15104,15105,15106,15107,15108,15109,15110,15111,15112,15113,15114,15115,15116,15119,15120,15121,15122,15123,15124,15125,15126,15127,15128,15129,15130,15131,15132,15133,15134,15135,15136,15138,15140,15141,15142,15143,15144,15145,15146,15147,15148,15149,15151,15152,15153,15154,15155,15157,15158,15159,15160,15161,15162,15163,15164,15165,15167,15168,15169,15170,15171,15172,15173,15174,15175,15176,15177,15178,15179,15180,15181,15182,15183,15185,15186,15188,15189,15190,15191,15192,15193,15194,15195,15196,15197,15198,15199,15200,15201,15202,15204,15205,15206,15207,15208,15209,15210,15212,15213,15214,15215,15216,15217,15218,15219,15220,15221,15222,15223,15224,15225,15226,15227,15228,15229,15230,15231,15232,15233,15234,15235,15236,15237,15238,15239,15240,15242,15243,15244,15245,15246,15247,15248,15249,15250,15251,15253,15254,15255,15256,15257,15258,15259,15260,15261,15262,15263,15264,15265,15266,15267,15268,15269,15270,15271,15272,15274,15275,15276,15277,15278,15279,15280,15281,15282,15283,15285,15286,15287,15288,15289,15290,15291,15292,15293,15294,15295,15296,15297,15298,15299,15300,15301,15302,15303,15304,15305,15306,15307,15308,15309,15310,15311,15312,15313,15314,15315,15316,15317,15318,15319,15320,15321,15322,15323,15324,15325,15326,15327,15328,15329,15330,15331,15332,15333,15334,15335,15336,15337,15338,15339,15340,15341,15342,15343,15344,15345,15346,15347,15348,15349,15350,15351,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> exhausted79={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12305,12306,12307,12308,12309,12310,12311,12312,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12325,12326,12328,12329,12330,12331,12332,12333,12334,12336,12338,12339,12341,12342,12343,12345,12346,12349,12350,12351,12352,12354,12355,12356,12357,12359,12360,12363,12365,12367,12368,12369,12370,12371,12373,12375,12376,12378,12379,12380,12382,12383,12385,12386,12389,12391,12392,12393,12394,12395,12396,12398,12400,12402,12405,12406,12407,12409,12411,12414,12415,12416,12417,12419,12423,12426,12427,12428,12429,12431,12432,12433,12436,12439,12440,12442,12443,12444,12446,12447,12450,12451,12452,12453,12456,12458,12459,12460,12461,12464,12467,12468,12469,12470,12471,12472,12473,12474,12475,12476,12479,12484,12485,12486,12488,12489,12493,12495,12496,12498,12499,12500,12503,12504,12505,12507,12511,12512,12513,12515,12517,12518,12520,12523,12524,12526,12528,12530,12533,12534,12535,12536,12538,12539,12540,12541,12544,12545,12546,12547,12548,12550,12551,12553,12555,12558,12562,12563,12565,12567,12569,12571,12573,12575,12577,12579,12583,12588,12589,12591,12592,12595,12597,12598,12601,12605,12610,12612,12613,12615,12617,12619,12621,12623,12625,12627,12630,12631,12635,12639,12641,12643,12645,12649,12653,12660,12663,12665,12667,12670,12671,12673,12674,12678,12682,12683,12685,12687,12693,12697,12699,12702,12703,12711,12715,12717,12721,12729,12732,12733,12735,12737,12743,12745,12749,12750,12755,12763,12765,12783,12787,12791,12805,12813,12817,12823,12827,12831,12835,12847,12855,12857,12859,12865,12875,12885,12889,12895,12896,12903,12909,12915,12925,12933,12949,12951,12955,12967,12982,12983,12990,12991,13002,13003,13005,13017,13023,13047,13063,13075,13105,13115,13125,13143,13177,13183,13245,13260,13311,13402,13422,13423,13435,13503,13504,13543,13645,13743,13835,13863,13904,13965,14031,14143,14152,14155,14212,14224,14245,14257,14270,14297,14332,14372,14407,14423,14431,14452,14463,14470,14483,14485,14503,14533,14545,14550,14555,14575,14583,14585,14605,14612,14614,14623,14632,14635,14652,14657,14662,14663,14671,14675,14677,14685,14697,14702,14704,14725,14743,14751,14754,14765,14767,14773,14777,14791,14795,14803,14805,14815,14823,14825,14826,14830,14843,14845,14853,14863,14875,14887,14893,14897,14902,14903,14911,14915,14917,14925,14932,14935,14943,14945,14950,14951,14956,14961,14963,14965,14974,14977,14983,14984,14987,14989,14991,14995,14998,15004,15005,15007,15013,15017,15023,15025,15026,15027,15031,15035,15037,15041,15045,15047,15052,15055,15059,15061,15063,15065,15070,15071,15075,15076,15078,15083,15085,15087,15089,15093,15094,15097,15100,15103,15104,15107,15109,15111,15115,15116,15121,15122,15123,15124,15126,15131,15135,15140,15141,15143,15144,15146,15147,15148,15149,15152,15154,15159,15161,15162,15167,15168,15170,15172,15174,15176,15178,15180,15182,15188,15189,15190,15192,15193,15197,15199,15201,15205,15208,15210,15215,15217,15218,15219,15222,15223,15228,15229,15233,15235,15236,15239,15242,15243,15244,15246,15247,15248,15255,15257,15258,15261,15263,15266,15268,15270,15271,15276,15277,15278,15281,15282,15285,15286,15287,15289,15290,15291,15293,15296,15299,15300,15301,15302,15304,15307,15309,15312,15313,15314,15315,15316,15317,15319,15320,15322,15323,15325,15326,15328,15329,15330,15331,15333,15335,15336,15337,15338,15339,15340,15341,15343,15345,15346,15347,15348,15349,15350,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> attempted80={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12304,12305,12306,12307,12308,12309,12310,12311,12312,12313,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12324,12325,12326,12327,12328,12329,12330,12331,12332,12333,12334,12335,12336,12337,12338,12339,12340,12341,12342,12343,12344,12345,12346,12347,12348,12349,12350,12351,12352,12353,12354,12355,12356,12357,12358,12359,12360,12361,12362,12363,12364,12365,12366,12367,12368,12369,12370,12371,12372,12373,12374,12375,12376,12377,12378,12379,12380,12381,12382,12383,12384,12385,12386,12387,12388,12389,12390,12391,12392,12393,12394,12395,12396,12397,12398,12400,12401,12402,12403,12404,12405,12406,12407,12408,12409,12410,12411,12412,12413,12414,12415,12416,12417,12418,12419,12420,12421,12422,12423,12424,12425,12426,12427,12428,12429,12430,12431,12432,12433,12435,12436,12437,12438,12439,12440,12441,12442,12443,12444,12445,12446,12447,12449,12450,12451,12452,12453,12454,12455,12456,12457,12458,12459,12460,12461,12462,12463,12464,12465,12466,12467,12468,12469,12470,12471,12472,12473,12474,12475,12476,12478,12479,12480,12481,12482,12483,12484,12485,12486,12487,12488,12489,12491,12492,12493,12495,12496,12497,12498,12499,12500,12501,12502,12503,12504,12505,12506,12507,12508,12509,12510,12511,12512,12513,12514,12515,12516,12517,12518,12519,12520,12521,12523,12524,12525,12526,12527,12528,12529,12530,12531,12533,12534,12535,12536,12537,12538,12539,12540,12541,12543,12544,12545,12546,12547,12548,12549,12550,12551,12552,12553,12554,12555,12556,12557,12558,12561,12562,12563,12564,12565,12566,12567,12568,12569,12570,12571,12572,12573,12574,12575,12576,12577,12578,12579,12580,12582,12583,12584,12585,12586,12587,12588,12589,12590,12591,12592,12594,12595,12596,12597,12598,12600,12601,12602,12603,12604,12605,12606,12608,12609,12610,12612,12613,12614,12615,12616,12617,12618,12619,12620,12621,12622,12623,12624,12625,12626,12627,12628,12629,12630,12631,12632,12634,12635,12636,12638,12639,12640,12641,12642,12643,12644,12645,12647,12648,12649,12650,12652,12653,12654,12655,12656,12657,12658,12660,12662,12663,12664,12665,12666,12667,12668,12669,12670,12671,12672,12673,12674,12675,12676,12677,12678,12680,12682,12683,12684,12685,12686,12687,12688,12690,12692,12693,12694,12695,12696,12697,12699,12700,12702,12703,12704,12705,12706,12708,12710,12711,12712,12714,12715,12716,12717,12718,12720,12721,12722,12723,12724,12725,12726,12728,12729,12730,12732,12733,12734,12735,12736,12737,12738,12739,12740,12742,12743,12744,12745,12749,12750,12752,12754,12755,12756,12758,12760,12762,12763,12764,12765,12768,12769,12770,12772,12773,12774,12776,12777,12778,12780,12782,12783,12784,12785,12786,12787,12788,12789,12790,12791,12792,12794,12795,12796,12798,12801,12802,12804,12805,12807,12808,12810,12812,12813,12814,12816,12817,12820,12822,12823,12824,12825,12826,12827,12828,12830,12831,12832,12834,12835,12836,12837,12838,12840,12842,12843,12844,12845,12846,12847,12850,12852,12854,12855,12856,12857,12859,12860,12862,12863,12864,12865,12866,12870,12872,12874,12875,12876,12878,12882,12883,12884,12885,12886,12888,12889,12890,12892,12893,12894,12895,12896,12897,12898,12900,12902,12903,12904,12906,12909,12910,12912,12914,12915,12916,12918,12922,12924,12925,12928,12929,12930,12932,12933,12935,12936,12937,12940,12942,12944,12945,12946,12948,12949,12950,12951,12952,12954,12955,12956,12958,12961,12962,12965,12967,12968,12970,12972,12974,12976,12977,12980,12982,12983,12984,12985,12987,12990,12991,12992,12994,12996,12998,13000,13002,13003,13004,13005,13008,13010,13012,13014,13016,13017,13020,13022,13023,13024,13026,13030,13032,13034,13035,13037,13038,13042,13044,13047,13048,13050,13052,13053,13056,13057,13060,13062,13063,13064,13066,13070,13071,13072,13074,13075,13076,13078,13082,13084,13085,13089,13090,13092,13096,13100,13102,13104,13105,13109,13110,13112,13114,13115,13116,13118,13122,13124,13125,13128,13130,13132,13134,13136,13140,13142,13143,13144,13147,13150,13151,13152,13154,13158,13162,13164,13168,13170,13172,13173,13176,13177,13180,13182,13183,13184,13186,13190,13192,13194,13195,13198,13202,13203,13204,13206,13210,13212,13216,13217,13220,13222,13223,13224,13230,13232,13234,13236,13238,13242,13244,13245,13249,13250,13252,13256,13260,13262,13264,13269,13270,13272,13275,13276,13278,13282,13284,13288,13290,13292,13296,13297,13300,13302,13304,13310,13311,13312,13314,13318,13322,13325,13328,13330,13332,13336,13340,13344,13345,13350,13352,13354,13358,13362,13364,13370,13372,13377,13380,13384,13386,13390,13392,13394,13398,13402,13404,13410,13412,13413,13416,13420,13422,13423,13424,13430,13432,13435,13436,13438,13442,13450,13452,13456,13460,13462,13464,13470,13472,13474,13478,13482,13488,13490,13492,13496,13500,13502,13503,13504,13505,13510,13511,13512,13514,13522,13524,13525,13530,13532,13537,13540,13543,13544,13550,13552,13554,13558,13562,13564,13570,13572,13576,13577,13580,13584,13586,13590,13592,13596,13598,13602,13610,13612,13616,13622,13624,13630,13632,13634,13636,13638,13642,13645,13648,13650,13652,13656,13660,13664,13665,13670,13672,13674,13678,13682,13688,13690,13692,13694,13700,13702,13704,13710,13711,13712,13714,13718,13722,13723,13724,13730,13732,13736,13737,13740,13742,13743,13744,13746,13750,13752,13758,13762,13770,13772,13776,13780,13782,13784,13790,13792,13794,13796,13798,13802,13804,13810,13812,13816,13820,13822,13824,13825,13830,13832,13834,13835,13838,13842,13845,13848,13850,13852,13856,13860,13862,13863,13864,13870,13871,13872,13874,13878,13882,13884,13890,13892,13897,13900,13904,13906,13910,13912,13914,13918,13922,13923,13924,13932,13936,13937,13940,13942,13943,13944,13950,13952,13954,13956,13958,13962,13964,13965,13970,13972,13976,13980,13982,13984,13990,13992,13995,13996,13998,14002,14007,14008,14010,14012,14016,14020,14022,14024,14030,14031,14032,14034,14038,14042,14045,14048,14050,14052,14056,14060,14064,14070,14072,14074,14078,14082,14084,14090,14092,14097,14100,14104,14106,14110,14112,14114,14118,14122,14124,14130,14132,14133,14136,14140,14142,14143,14144,14150,14152,14155,14156,14158,14162,14170,14172,14176,14180,14182,14184,14190,14192,14194,14198,14202,14208,14210,14212,14216,14220,14222,14223,14224,14225,14230,14231,14232,14234,14242,14244,14245,14250,14252,14257,14260,14264,14270,14272,14274,14278,14282,14284,14290,14292,14296,14297,14300,14304,14306,14310,14312,14315,14316,14318,14322,14330,14332,14336,14342,14344,14350,14352,14354,14356,14358,14362,14368,14369,14370,14372,14374,14376,14380,14384,14385,14390,14392,14394,14398,14402,14407,14408,14410,14412,14414,14417,14420,14422,14423,14424,14428,14430,14431,14432,14434,14438,14442,14443,14444,14450,14452,14456,14457,14460,14462,14463,14464,14465,14466,14470,14472,14474,14476,14478,14480,14482,14483,14485,14487,14490,14492,14496,14500,14502,14503,14504,14510,14512,14514,14516,14518,14522,14524,14528,14530,14532,14533,14536,14537,14540,14542,14544,14545,14546,14550,14552,14554,14555,14558,14562,14564,14565,14568,14570,14572,14574,14575,14576,14577,14580,14582,14583,14584,14585,14590,14591,14592,14594,14598,14601,14602,14604,14605,14609,14610,14612,14614,14616,14617,14620,14622,14623,14624,14625,14626,14630,14632,14634,14635,14638,14640,14642,14643,14644,14648,14650,14652,14654,14656,14657,14660,14662,14663,14664,14666,14670,14671,14672,14674,14675,14676,14677,14678,14682,14684,14685,14686,14688,14690,14692,14693,14694,14696,14697,14700,14702,14704,14705,14706,14710,14712,14714,14715,14716,14718,14722,14724,14725,14728,14729,14730,14732,14734,14735,14736,14737,14738,14740,14742,14743,14744,14745,14747,14748,14750,14751,14752,14754,14756,14758,14761,14762,14764,14765,14767,14768,14770,14772,14773,14774,14776,14777,14780,14782,14783,14784,14785,14786,14787,14788,14790,14791,14792,14794,14795,14796,14798,14800,14801,14802,14803,14804,14805,14806,14808,14810,14812,14814,14815,14816,14817,14820,14822,14823,14824,14825,14826,14830,14831,14832,14834,14835,14836,14837,14838,14840,14842,14843,14844,14845,14846,14848,14849,14850,14852,14853,14854,14856,14857,14858,14860,14862,14863,14864,14865,14866,14867,14870,14872,14873,14874,14875,14876,14878,14880,14882,14884,14885,14887,14888,14889,14890,14892,14893,14894,14895,14896,14897,14898,14900,14902,14903,14904,14905,14906,14908,14909,14910,14911,14912,14914,14915,14917,14918,14921,14922,14923,14924,14925,14926,14928,14930,14932,14933,14934,14935,14936,14937,14939,14940,14942,14943,14944,14945,14946,14948,14950,14951,14952,14954,14955,14956,14958,14960,14961,14962,14963,14964,14965,14966,14968,14969,14970,14972,14974,14975,14976,14977,14978,14980,14982,14983,14984,14985,14986,14987,14989,14990,14991,14992,14993,14994,14995,14996,14997,14998,15000,15002,15003,15004,15005,15006,15007,15008,15009,15010,15012,15013,15014,15016,15017,15018,15020,15022,15023,15024,15025,15026,15027,15028,15030,15031,15032,15033,15034,15035,15036,15037,15038,15041,15042,15044,15045,15046,15047,15048,15049,15050,15052,15053,15054,15055,15056,15057,15058,15059,15060,15061,15062,15063,15064,15065,15066,15068,15069,15070,15071,15072,15074,15075,15076,15077,15078,15079,15080,15081,15082,15083,15084,15085,15086,15087,15088,15089,15090,15092,15093,15094,15095,15096,15097,15098,15099,15100,15102,15103,15104,15105,15106,15107,15108,15109,15110,15111,15112,15113,15114,15115,15116,15119,15120,15121,15122,15123,15124,15125,15126,15127,15128,15129,15130,15131,15132,15133,15134,15135,15136,15138,15140,15141,15142,15143,15144,15145,15146,15147,15148,15149,15150,15151,15152,15153,15154,15155,15157,15158,15159,15160,15161,15162,15163,15164,15165,15167,15168,15169,15170,15171,15172,15173,15174,15175,15176,15177,15178,15179,15180,15181,15182,15183,15185,15186,15188,15189,15190,15191,15192,15193,15194,15195,15196,15197,15198,15199,15200,15201,15202,15204,15205,15206,15207,15208,15209,15210,15211,15212,15213,15214,15215,15216,15217,15218,15219,15220,15221,15222,15223,15224,15225,15226,15227,15228,15229,15230,15231,15232,15233,15234,15235,15236,15237,15238,15239,15240,15242,15243,15244,15245,15246,15247,15248,15249,15250,15251,15252,15253,15254,15255,15256,15257,15258,15259,15260,15261,15262,15263,15264,15265,15266,15267,15268,15269,15270,15271,15272,15273,15274,15275,15276,15277,15278,15279,15280,15281,15282,15283,15285,15286,15287,15288,15289,15290,15291,15292,15293,15294,15295,15296,15297,15298,15299,15300,15301,15302,15303,15304,15305,15306,15307,15308,15309,15310,15311,15312,15313,15314,15315,15316,15317,15318,15319,15320,15321,15322,15323,15324,15325,15326,15327,15328,15329,15330,15331,15332,15333,15334,15335,15336,15337,15338,15339,15340,15341,15342,15343,15344,15345,15346,15347,15348,15349,15350,15351,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> exhausted80={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12305,12306,12307,12308,12309,12310,12311,12312,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12325,12326,12328,12329,12330,12331,12332,12333,12334,12336,12338,12339,12341,12342,12343,12345,12346,12349,12350,12351,12352,12354,12355,12356,12357,12359,12360,12363,12365,12367,12368,12369,12370,12371,12373,12375,12376,12378,12379,12380,12382,12383,12385,12386,12389,12391,12392,12393,12394,12395,12396,12398,12400,12402,12405,12406,12407,12409,12411,12414,12415,12416,12417,12419,12423,12426,12427,12428,12429,12431,12432,12433,12436,12439,12440,12442,12443,12444,12446,12447,12450,12451,12452,12453,12456,12458,12459,12460,12461,12464,12467,12468,12469,12470,12471,12472,12473,12474,12475,12476,12479,12484,12485,12486,12488,12489,12493,12495,12496,12498,12499,12500,12503,12504,12505,12507,12511,12512,12513,12515,12517,12518,12520,12523,12524,12526,12528,12530,12533,12534,12535,12536,12538,12539,12540,12541,12544,12545,12546,12547,12548,12550,12551,12553,12555,12558,12562,12563,12565,12567,12569,12571,12573,12575,12577,12579,12583,12587,12588,12589,12591,12592,12595,12597,12598,12601,12605,12610,12612,12613,12615,12617,12619,12621,12623,12625,12627,12630,12631,12635,12639,12641,12643,12645,12647,12649,12653,12655,12660,12663,12665,12667,12670,12671,12673,12674,12678,12682,12683,12685,12687,12693,12695,12697,12699,12702,12703,12711,12715,12717,12721,12729,12732,12733,12735,12737,12739,12743,12745,12749,12750,12755,12763,12765,12783,12787,12791,12805,12807,12813,12817,12823,12827,12831,12835,12847,12855,12857,12859,12865,12875,12883,12885,12889,12895,12896,12903,12909,12915,12925,12933,12935,12949,12951,12955,12967,12982,12983,12990,12991,13002,13003,13005,13017,13023,13047,13053,13063,13071,13075,13105,13115,13125,13143,13177,13183,13223,13245,13260,13311,13402,13422,13423,13435,13503,13504,13543,13645,13723,13743,13835,13863,13904,13965,14031,14143,14152,14155,14212,14224,14245,14257,14270,14297,14315,14332,14372,14407,14423,14431,14443,14452,14463,14470,14483,14485,14503,14533,14545,14550,14555,14575,14583,14585,14605,14612,14614,14623,14632,14635,14652,14657,14662,14663,14671,14675,14677,14685,14697,14702,14704,14725,14743,14747,14751,14754,14765,14767,14773,14777,14791,14795,14803,14805,14815,14823,14825,14826,14830,14843,14845,14853,14863,14867,14875,14887,14893,14897,14902,14903,14911,14915,14917,14923,14925,14932,14935,14943,14945,14950,14951,14956,14961,14963,14965,14974,14977,14983,14984,14987,14989,14991,14995,14998,15004,15005,15007,15013,15017,15023,15025,15026,15027,15031,15035,15037,15041,15045,15047,15052,15055,15059,15061,15063,15065,15069,15070,15071,15075,15076,15078,15083,15085,15087,15089,15093,15094,15097,15100,15103,15104,15107,15109,15111,15115,15116,15121,15122,15123,15124,15126,15131,15135,15140,15141,15143,15144,15146,15147,15148,15149,15152,15154,15159,15161,15162,15167,15168,15170,15172,15174,15176,15178,15180,15182,15188,15189,15190,15192,15193,15197,15199,15201,15205,15208,15210,15215,15217,15218,15219,15222,15223,15228,15229,15233,15235,15236,15239,15242,15243,15244,15246,15247,15248,15255,15257,15258,15261,15263,15266,15268,15270,15271,15273,15276,15277,15278,15281,15282,15285,15286,15287,15289,15290,15291,15293,15296,15299,15300,15301,15302,15304,15307,15309,15312,15313,15314,15315,15316,15317,15319,15320,15322,15323,15325,15326,15328,15329,15330,15331,15333,15335,15336,15337,15338,15339,15340,15341,15343,15345,15346,15347,15348,15349,15350,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> attempted81={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12304,12305,12306,12307,12308,12309,12310,12311,12312,12313,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12324,12325,12326,12327,12328,12329,12330,12331,12332,12333,12334,12335,12336,12337,12338,12339,12340,12341,12342,12343,12344,12345,12346,12347,12348,12349,12350,12351,12352,12353,12354,12355,12356,12357,12358,12359,12360,12361,12362,12363,12364,12365,12366,12367,12368,12369,12370,12371,12372,12373,12374,12375,12376,12377,12378,12379,12380,12381,12382,12383,12384,12385,12386,12387,12388,12389,12390,12391,12392,12393,12394,12395,12396,12397,12398,12400,12401,12402,12403,12404,12405,12406,12407,12408,12409,12410,12411,12412,12413,12414,12415,12416,12417,12418,12419,12420,12421,12422,12423,12424,12425,12426,12427,12428,12429,12430,12431,12432,12433,12435,12436,12437,12438,12439,12440,12441,12442,12443,12444,12445,12446,12447,12449,12450,12451,12452,12453,12454,12455,12456,12457,12458,12459,12460,12461,12462,12463,12464,12465,12466,12467,12468,12469,12470,12471,12472,12473,12474,12475,12476,12478,12479,12480,12481,12482,12483,12484,12485,12486,12487,12488,12489,12490,12491,12492,12493,12495,12496,12497,12498,12499,12500,12501,12502,12503,12504,12505,12506,12507,12508,12509,12510,12511,12512,12513,12514,12515,12516,12517,12518,12519,12520,12521,12523,12524,12525,12526,12527,12528,12529,12530,12531,12533,12534,12535,12536,12537,12538,12539,12540,12541,12543,12544,12545,12546,12547,12548,12549,12550,12551,12552,12553,12554,12555,12556,12557,12558,12560,12561,12562,12563,12564,12565,12566,12567,12568,12569,12570,12571,12572,12573,12574,12575,12576,12577,12578,12579,12580,12582,12583,12584,12585,12586,12587,12588,12589,12590,12591,12592,12594,12595,12596,12597,12598,12600,12601,12602,12603,12604,12605,12606,12608,12609,12610,12612,12613,12614,12615,12616,12617,12618,12619,12620,12621,12622,12623,12624,12625,12626,12627,12628,12629,12630,12631,12632,12634,12635,12636,12638,12639,12640,12641,12642,12643,12644,12645,12647,12648,12649,12650,12652,12653,12654,12655,12656,12657,12658,12660,12662,12663,12664,12665,12666,12667,12668,12669,12670,12671,12672,12673,12674,12675,12676,12677,12678,12680,12682,12683,12684,12685,12686,12687,12688,12690,12692,12693,12694,12695,12696,12697,12699,12700,12702,12703,12704,12705,12706,12708,12710,12711,12712,12714,12715,12716,12717,12718,12720,12721,12722,12723,12724,12725,12726,12728,12729,12730,12732,12733,12734,12735,12736,12737,12738,12739,12740,12741,12742,12743,12744,12745,12746,12749,12750,12751,12752,12754,12755,12756,12758,12760,12762,12763,12764,12765,12768,12769,12770,12772,12773,12774,12776,12777,12778,12780,12782,12783,12784,12785,12786,12787,12788,12789,12790,12791,12792,12794,12795,12796,12798,12801,12802,12804,12805,12807,12808,12810,12812,12813,12814,12816,12817,12820,12822,12823,12824,12825,12826,12827,12828,12830,12831,12832,12834,12835,12836,12837,12838,12840,12842,12843,12844,12845,12846,12847,12848,12850,12852,12853,12854,12855,12856,12857,12859,12860,12862,12863,12864,12865,12866,12870,12872,12874,12875,12876,12878,12880,12882,12883,12884,12885,12886,12888,12889,12890,12892,12893,12894,12895,12896,12897,12898,12900,12902,12903,12904,12906,12907,12909,12910,12912,12914,12915,12916,12918,12922,12924,12925,12928,12929,12930,12932,12933,12934,12935,12936,12937,12940,12942,12944,12945,12946,12948,12949,12950,12951,12952,12954,12955,12956,12958,12961,12962,12964,12965,12967,12968,12970,12972,12974,12975,12976,12977,12980,12982,12983,12984,12985,12987,12990,12991,12992,12994,12996,12998,13000,13002,13003,13004,13005,13008,13010,13012,13014,13016,13017,13020,13022,13023,13024,13025,13026,13030,13032,13034,13035,13036,13037,13038,13042,13043,13044,13046,13047,13048,13050,13052,13053,13056,13057,13060,13062,13063,13064,13066,13070,13071,13072,13074,13075,13076,13078,13082,13084,13085,13089,13090,13092,13093,13095,13096,13100,13102,13104,13105,13109,13110,13112,13114,13115,13116,13118,13122,13124,13125,13128,13130,13132,13134,13136,13140,13142,13143,13144,13147,13150,13151,13152,13154,13158,13162,13164,13165,13168,13170,13172,13173,13174,13176,13177,13180,13182,13183,13184,13186,13190,13192,13194,13195,13197,13198,13202,13203,13204,13206,13210,13212,13216,13217,13220,13222,13223,13224,13226,13230,13232,13234,13236,13238,13242,13244,13245,13249,13250,13252,13256,13260,13262,13264,13269,13270,13272,13275,13276,13278,13282,13284,13288,13290,13292,13296,13297,13300,13302,13304,13308,13310,13311,13312,13314,13318,13322,13325,13328,13330,13332,13336,13340,13344,13345,13350,13351,13352,13354,13358,13362,13364,13370,13372,13377,13380,13383,13384,13386,13390,13392,13394,13398,13402,13403,13404,13410,13412,13413,13416,13420,13422,13423,13424,13430,13432,13435,13436,13438,13442,13448,13450,13452,13456,13460,13462,13464,13470,13472,13474,13478,13482,13485,13488,13490,13492,13496,13500,13502,13503,13504,13505,13510,13511,13512,13514,13518,13522,13524,13525,13530,13532,13534,13536,13537,13540,13542,13543,13544,13546,13550,13552,13554,13558,13562,13564,13570,13572,13576,13577,13580,13583,13584,13586,13590,13592,13596,13598,13602,13610,13612,13616,13620,13622,13624,13630,13632,13634,13635,13636,13638,13642,13645,13648,13650,13652,13656,13660,13662,13664,13665,13669,13670,13672,13674,13678,13682,13685,13688,13690,13692,13694,13700,13702,13704,13710,13711,13712,13714,13718,13722,13723,13724,13730,13732,13736,13737,13740,13742,13743,13744,13746,13750,13752,13754,13758,13762,13763,13770,13772,13776,13780,13782,13783,13784,13790,13792,13794,13796,13798,13802,13804,13810,13812,13813,13816,13820,13822,13824,13825,13830,13832,13834,13835,13838,13842,13844,13845,13848,13850,13852,13854,13856,13860,13862,13863,13864,13870,13871,13872,13874,13878,13882,13884,13885,13890,13892,13894,13896,13897,13900,13902,13904,13906,13910,13912,13914,13918,13922,13923,13924,13930,13932,13936,13937,13940,13942,13943,13944,13946,13950,13952,13954,13956,13958,13962,13964,13965,13970,13972,13976,13980,13982,13984,13990,13992,13995,13996,13998,14002,14007,14008,14010,14012,14016,14020,14022,14024,14030,14031,14032,14034,14038,14042,14045,14048,14050,14052,14056,14060,14064,14070,14071,14072,14074,14078,14082,14084,14090,14092,14097,14100,14103,14104,14106,14110,14112,14114,14118,14122,14123,14124,14130,14132,14133,14136,14140,14142,14143,14144,14150,14152,14155,14156,14158,14162,14168,14170,14172,14176,14180,14182,14184,14190,14192,14194,14198,14202,14205,14208,14210,14212,14216,14220,14222,14223,14224,14225,14230,14231,14232,14234,14238,14242,14244,14245,14250,14252,14254,14256,14257,14260,14262,14264,14266,14270,14272,14274,14278,14282,14284,14290,14292,14296,14297,14300,14302,14303,14304,14306,14310,14312,14315,14316,14318,14322,14330,14332,14336,14340,14342,14344,14350,14352,14354,14355,14356,14358,14362,14368,14369,14370,14372,14374,14376,14380,14382,14384,14385,14389,14390,14392,14394,14398,14402,14404,14405,14407,14408,14410,14412,14414,14417,14420,14422,14423,14424,14428,14430,14431,14432,14434,14438,14441,14442,14443,14444,14448,14450,14452,14456,14457,14460,14462,14463,14464,14465,14466,14470,14472,14474,14476,14478,14480,14482,14483,14485,14487,14490,14492,14494,14496,14500,14502,14503,14504,14510,14512,14514,14516,14518,14522,14524,14528,14530,14532,14533,14534,14536,14537,14540,14542,14544,14545,14546,14550,14552,14554,14555,14558,14562,14564,14565,14568,14570,14572,14574,14575,14576,14577,14580,14582,14583,14584,14585,14588,14590,14591,14592,14594,14596,14598,14601,14602,14603,14604,14605,14609,14610,14612,14614,14616,14617,14620,14622,14623,14624,14625,14626,14630,14632,14634,14635,14636,14638,14640,14642,14643,14644,14645,14646,14648,14650,14652,14654,14656,14657,14660,14662,14663,14664,14666,14670,14671,14672,14674,14675,14676,14677,14678,14682,14684,14685,14686,14688,14689,14690,14692,14693,14694,14696,14697,14699,14700,14702,14704,14705,14706,14709,14710,14712,14714,14715,14716,14718,14720,14722,14724,14725,14728,14729,14730,14732,14734,14735,14736,14737,14738,14740,14742,14743,14744,14745,14747,14748,14749,14750,14751,14752,14754,14756,14758,14761,14762,14764,14765,14767,14768,14770,14772,14773,14774,14776,14777,14780,14782,14783,14784,14785,14786,14787,14788,14790,14791,14792,14794,14795,14796,14798,14800,14801,14802,14803,14804,14805,14806,14808,14810,14812,14814,14815,14816,14817,14820,14822,14823,14824,14825,14826,14830,14831,14832,14834,14835,14836,14837,14838,14840,14842,14843,14844,14845,14846,14848,14849,14850,14852,14853,14854,14856,14857,14858,14860,14862,14863,14864,14865,14866,14867,14870,14872,14873,14874,14875,14876,14878,14880,14882,14884,14885,14887,14888,14889,14890,14892,14893,14894,14895,14896,14897,14898,14900,14902,14903,14904,14905,14906,14908,14909,14910,14911,14912,14914,14915,14916,14917,14918,14920,14921,14922,14923,14924,14925,14926,14928,14929,14930,14932,14933,14934,14935,14936,14937,14939,14940,14942,14943,14944,14945,14946,14947,14948,14950,14951,14952,14954,14955,14956,14958,14960,14961,14962,14963,14964,14965,14966,14968,14969,14970,14972,14974,14975,14976,14977,14978,14980,14982,14983,14984,14985,14986,14987,14989,14990,14991,14992,14993,14994,14995,14996,14997,14998,15000,15002,15003,15004,15005,15006,15007,15008,15009,15010,15012,15013,15014,15016,15017,15018,15020,15022,15023,15024,15025,15026,15027,15028,15030,15031,15032,15033,15034,15035,15036,15037,15038,15040,15041,15042,15044,15045,15046,15047,15048,15049,15050,15052,15053,15054,15055,15056,15057,15058,15059,15060,15061,15062,15063,15064,15065,15066,15067,15068,15069,15070,15071,15072,15074,15075,15076,15077,15078,15079,15080,15081,15082,15083,15084,15085,15086,15087,15088,15089,15090,15092,15093,15094,15095,15096,15097,15098,15099,15100,15102,15103,15104,15105,15106,15107,15108,15109,15110,15111,15112,15113,15114,15115,15116,15119,15120,15121,15122,15123,15124,15125,15126,15127,15128,15129,15130,15131,15132,15133,15134,15135,15136,15138,15140,15141,15142,15143,15144,15145,15146,15147,15148,15149,15150,15151,15152,15153,15154,15155,15157,15158,15159,15160,15161,15162,15163,15164,15165,15167,15168,15169,15170,15171,15172,15173,15174,15175,15176,15177,15178,15179,15180,15181,15182,15183,15185,15186,15187,15188,15189,15190,15191,15192,15193,15194,15195,15196,15197,15198,15199,15200,15201,15202,15204,15205,15206,15207,15208,15209,15210,15211,15212,15213,15214,15215,15216,15217,15218,15219,15220,15221,15222,15223,15224,15225,15226,15227,15228,15229,15230,15231,15232,15233,15234,15235,15236,15237,15238,15239,15240,15242,15243,15244,15245,15246,15247,15248,15249,15250,15251,15252,15253,15254,15255,15256,15257,15258,15259,15260,15261,15262,15263,15264,15265,15266,15267,15268,15269,15270,15271,15272,15273,15274,15275,15276,15277,15278,15279,15280,15281,15282,15283,15285,15286,15287,15288,15289,15290,15291,15292,15293,15294,15295,15296,15297,15298,15299,15300,15301,15302,15303,15304,15305,15306,15307,15308,15309,15310,15311,15312,15313,15314,15315,15316,15317,15318,15319,15320,15321,15322,15323,15324,15325,15326,15327,15328,15329,15330,15331,15332,15333,15334,15335,15336,15337,15338,15339,15340,15341,15342,15343,15344,15345,15346,15347,15348,15349,15350,15351,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> exhausted81={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12305,12306,12307,12308,12309,12310,12311,12312,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12325,12326,12328,12329,12330,12331,12332,12333,12334,12336,12338,12339,12341,12342,12343,12345,12346,12349,12350,12351,12352,12354,12355,12356,12357,12359,12360,12363,12365,12367,12368,12369,12370,12371,12373,12375,12376,12378,12379,12380,12382,12383,12385,12386,12389,12391,12392,12393,12394,12395,12396,12398,12400,12402,12405,12406,12407,12409,12411,12414,12415,12416,12417,12419,12423,12426,12427,12428,12429,12431,12432,12433,12436,12439,12440,12442,12443,12444,12446,12447,12450,12451,12452,12453,12456,12458,12459,12460,12461,12464,12467,12468,12469,12470,12471,12472,12473,12474,12475,12476,12479,12484,12485,12486,12488,12489,12490,12493,12495,12496,12498,12499,12500,12503,12504,12505,12507,12511,12512,12513,12515,12517,12518,12520,12523,12524,12526,12528,12530,12533,12534,12535,12536,12538,12539,12540,12541,12544,12545,12546,12547,12548,12550,12551,12553,12555,12558,12562,12563,12565,12567,12569,12571,12573,12575,12577,12579,12583,12587,12588,12589,12591,12592,12595,12597,12598,12601,12605,12610,12612,12613,12615,12617,12619,12621,12623,12625,12627,12630,12631,12635,12639,12641,12643,12645,12647,12649,12653,12655,12660,12663,12665,12667,12670,12671,12673,12674,12678,12682,12683,12685,12687,12693,12695,12697,12699,12702,12703,12711,12715,12717,12721,12729,12732,12733,12735,12737,12739,12743,12745,12749,12750,12751,12755,12763,12765,12783,12787,12791,12805,12807,12813,12817,12823,12827,12831,12835,12847,12855,12857,12859,12865,12875,12883,12885,12889,12895,12896,12903,12909,12915,12925,12933,12935,12949,12951,12955,12967,12982,12983,12990,12991,13002,13003,13005,13017,13023,13047,13053,13063,13071,13075,13095,13105,13115,13125,13143,13165,13177,13183,13223,13245,13260,13311,13383,13402,13422,13423,13435,13503,13504,13543,13645,13723,13743,13783,13835,13863,13904,13965,14031,14071,14103,14143,14152,14155,14212,14224,14245,14257,14270,14297,14315,14332,14372,14389,14407,14423,14431,14443,14452,14463,14470,14483,14485,14503,14533,14545,14550,14555,14575,14583,14585,14605,14612,14614,14623,14632,14635,14652,14657,14662,14663,14671,14675,14677,14685,14697,14699,14702,14704,14725,14743,14747,14749,14751,14754,14765,14767,14773,14777,14791,14795,14803,14805,14815,14823,14825,14826,14830,14843,14845,14853,14863,14867,14875,14887,14893,14897,14902,14903,14911,14915,14917,14923,14925,14932,14935,14943,14945,14947,14950,14951,14956,14961,14963,14965,14974,14977,14983,14984,14987,14989,14991,14995,14998,15004,15005,15007,15013,15017,15023,15025,15026,15027,15031,15035,15037,15041,15045,15047,15052,15055,15059,15061,15063,15065,15069,15070,15071,15075,15076,15078,15083,15085,15087,15089,15093,15094,15097,15100,15103,15104,15107,15109,15111,15115,15116,15121,15122,15123,15124,15126,15131,15135,15140,15141,15143,15144,15146,15147,15148,15149,15152,15154,15159,15161,15162,15167,15168,15170,15172,15174,15176,15178,15180,15182,15188,15189,15190,15192,15193,15197,15199,15201,15205,15208,15210,15215,15217,15218,15219,15222,15223,15228,15229,15233,15235,15236,15239,15242,15243,15244,15246,15247,15248,15255,15257,15258,15261,15263,15266,15268,15270,15271,15273,15276,15277,15278,15281,15282,15285,15286,15287,15289,15290,15291,15293,15296,15299,15300,15301,15302,15304,15307,15309,15312,15313,15314,15315,15316,15317,15319,15320,15322,15323,15325,15326,15328,15329,15330,15331,15333,15335,15336,15337,15338,15339,15340,15341,15343,15345,15346,15347,15348,15349,15350,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> attempted82={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12304,12305,12306,12307,12308,12309,12310,12311,12312,12313,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12324,12325,12326,12327,12328,12329,12330,12331,12332,12333,12334,12335,12336,12337,12338,12339,12340,12341,12342,12343,12344,12345,12346,12347,12348,12349,12350,12351,12352,12353,12354,12355,12356,12357,12358,12359,12360,12361,12362,12363,12364,12365,12366,12367,12368,12369,12370,12371,12372,12373,12374,12375,12376,12377,12378,12379,12380,12381,12382,12383,12384,12385,12386,12387,12388,12389,12390,12391,12392,12393,12394,12395,12396,12397,12398,12400,12401,12402,12403,12404,12405,12406,12407,12408,12409,12410,12411,12412,12413,12414,12415,12416,12417,12418,12419,12420,12421,12422,12423,12424,12425,12426,12427,12428,12429,12430,12431,12432,12433,12434,12435,12436,12437,12438,12439,12440,12441,12442,12443,12444,12445,12446,12447,12449,12450,12451,12452,12453,12454,12455,12456,12457,12458,12459,12460,12461,12462,12463,12464,12465,12466,12467,12468,12469,12470,12471,12472,12473,12474,12475,12476,12478,12479,12480,12481,12482,12483,12484,12485,12486,12487,12488,12489,12490,12491,12492,12493,12495,12496,12497,12498,12499,12500,12501,12502,12503,12504,12505,12506,12507,12508,12509,12510,12511,12512,12513,12514,12515,12516,12517,12518,12519,12520,12521,12523,12524,12525,12526,12527,12528,12529,12530,12531,12533,12534,12535,12536,12537,12538,12539,12540,12541,12543,12544,12545,12546,12547,12548,12549,12550,12551,12552,12553,12554,12555,12556,12557,12558,12560,12561,12562,12563,12564,12565,12566,12567,12568,12569,12570,12571,12572,12573,12574,12575,12576,12577,12578,12579,12580,12582,12583,12584,12585,12586,12587,12588,12589,12590,12591,12592,12594,12595,12596,12597,12598,12600,12601,12602,12603,12604,12605,12606,12608,12609,12610,12612,12613,12614,12615,12616,12617,12618,12619,12620,12621,12622,12623,12624,12625,12626,12627,12628,12629,12630,12631,12632,12634,12635,12636,12638,12639,12640,12641,12642,12643,12644,12645,12647,12648,12649,12650,12652,12653,12654,12655,12656,12657,12658,12660,12662,12663,12664,12665,12666,12667,12668,12669,12670,12671,12672,12673,12674,12675,12676,12677,12678,12680,12682,12683,12684,12685,12686,12687,12688,12689,12690,12692,12693,12694,12695,12696,12697,12699,12700,12702,12703,12704,12705,12706,12708,12710,12711,12712,12714,12715,12716,12717,12718,12720,12721,12722,12723,12724,12725,12726,12728,12729,12730,12732,12733,12734,12735,12736,12737,12738,12739,12740,12741,12742,12743,12744,12745,12746,12747,12749,12750,12751,12752,12754,12755,12756,12758,12760,12762,12763,12764,12765,12768,12769,12770,12772,12773,12774,12775,12776,12777,12778,12780,12782,12783,12784,12785,12786,12787,12788,12789,12790,12791,12792,12794,12795,12796,12798,12801,12802,12804,12805,12807,12808,12810,12812,12813,12814,12815,12816,12817,12820,12822,12823,12824,12825,12826,12827,12828,12830,12831,12832,12834,12835,12836,12837,12838,12840,12842,12843,12844,12845,12846,12847,12848,12850,12852,12853,12854,12855,12856,12857,12859,12860,12862,12863,12864,12865,12866,12867,12870,12872,12874,12875,12876,12877,12878,12880,12882,12883,12884,12885,12886,12888,12889,12890,12892,12893,12894,12895,12896,12897,12898,12900,12902,12903,12904,12906,12907,12909,12910,12911,12912,12914,12915,12916,12918,12922,12924,12925,12928,12929,12930,12932,12933,12934,12935,12936,12937,12940,12942,12943,12944,12945,12946,12948,12949,12950,12951,12952,12954,12955,12956,12958,12961,12962,12963,12964,12965,12966,12967,12968,12969,12970,12972,12974,12975,12976,12977,12980,12982,12983,12984,12985,12987,12988,12990,12991,12992,12994,12996,12998,13000,13002,13003,13004,13005,13008,13010,13012,13013,13014,13016,13017,13020,13022,13023,13024,13025,13026,13030,13032,13034,13035,13036,13037,13038,13042,13043,13044,13045,13046,13047,13048,13050,13052,13053,13056,13057,13060,13062,13063,13064,13065,13066,13068,13070,13071,13072,13074,13075,13076,13078,13082,13084,13085,13089,13090,13092,13093,13095,13096,13100,13102,13104,13105,13109,13110,13112,13114,13115,13116,13118,13122,13124,13125,13128,13130,13132,13134,13136,13137,13140,13142,13143,13144,13147,13150,13151,13152,13154,13155,13158,13162,13164,13165,13168,13170,13172,13173,13174,13176,13177,13180,13182,13183,13184,13185,13186,13190,13192,13194,13195,13197,13198,13202,13203,13204,13206,13210,13212,13216,13217,13220,13222,13223,13224,13226,13230,13232,13234,13236,13238,13242,13244,13245,13249,13250,13252,13253,13254,13256,13260,13262,13263,13264,13269,13270,13272,13275,13276,13278,13282,13284,13288,13290,13292,13296,13297,13300,13302,13304,13305,13308,13310,13311,13312,13314,13318,13322,13324,13325,13328,13330,13332,13336,13340,13342,13344,13345,13350,13351,13352,13354,13356,13358,13362,13363,13364,13365,13370,13372,13377,13380,13382,13383,13384,13386,13390,13392,13394,13398,13402,13403,13404,13410,13412,13413,13416,13420,13422,13423,13424,13430,13432,13434,13435,13436,13438,13442,13448,13450,13452,13456,13457,13460,13462,13464,13470,13472,13474,13475,13478,13482,13485,13488,13490,13492,13494,13496,13500,13502,13503,13504,13505,13510,13511,13512,13514,13518,13522,13524,13525,13530,13532,13534,13536,13537,13540,13542,13543,13544,13546,13550,13552,13554,13558,13562,13563,13564,13570,13572,13576,13577,13580,13582,13583,13584,13586,13590,13592,13595,13596,13598,13602,13604,13610,13612,13616,13620,13622,13624,13630,13632,13634,13635,13636,13638,13642,13645,13648,13649,13650,13652,13654,13656,13660,13662,13664,13665,13669,13670,13671,13672,13674,13678,13682,13685,13688,13690,13692,13694,13696,13697,13700,13702,13704,13710,13711,13712,13714,13718,13722,13723,13724,13730,13732,13736,13737,13740,13742,13743,13744,13746,13750,13752,13754,13758,13762,13763,13768,13770,13772,13776,13777,13780,13782,13783,13784,13790,13792,13794,13795,13796,13798,13802,13804,13810,13812,13813,13816,13820,13822,13824,13825,13830,13832,13834,13835,13838,13842,13844,13845,13848,13850,13852,13854,13856,13860,13862,13863,13864,13870,13871,13872,13874,13878,13882,13884,13885,13890,13892,13894,13896,13897,13900,13902,13904,13906,13910,13912,13914,13915,13918,13922,13923,13924,13930,13932,13936,13937,13940,13942,13943,13944,13946,13950,13952,13954,13956,13958,13962,13964,13965,13970,13972,13973,13976,13980,13982,13984,13989,13990,13992,13995,13996,13998,14002,14004,14007,14008,14010,14012,14016,14017,14020,14022,14024,14025,14030,14031,14032,14034,14038,14042,14044,14045,14048,14050,14052,14056,14060,14062,14064,14065,14070,14071,14072,14074,14078,14082,14083,14084,14090,14092,14097,14100,14102,14103,14104,14106,14110,14112,14114,14118,14122,14123,14124,14130,14132,14133,14136,14140,14142,14143,14144,14150,14152,14154,14155,14156,14158,14162,14168,14170,14172,14176,14177,14180,14182,14184,14190,14192,14194,14195,14198,14202,14205,14208,14210,14212,14214,14216,14220,14222,14223,14224,14225,14230,14231,14232,14234,14238,14242,14244,14245,14250,14252,14254,14256,14257,14260,14262,14264,14266,14270,14272,14274,14278,14282,14283,14284,14290,14292,14296,14297,14300,14302,14303,14304,14306,14310,14312,14315,14316,14318,14322,14324,14326,14330,14332,14336,14340,14342,14344,14350,14352,14354,14355,14356,14358,14362,14368,14369,14370,14372,14374,14376,14380,14382,14383,14384,14385,14389,14390,14391,14392,14394,14398,14402,14404,14405,14407,14408,14410,14412,14414,14416,14417,14420,14422,14423,14424,14428,14430,14431,14432,14434,14438,14441,14442,14443,14444,14448,14450,14452,14456,14457,14460,14462,14463,14464,14465,14466,14470,14472,14474,14475,14476,14478,14480,14482,14483,14485,14487,14488,14490,14492,14494,14496,14497,14500,14502,14503,14504,14510,14512,14514,14515,14516,14518,14522,14524,14525,14528,14529,14530,14532,14533,14534,14536,14537,14540,14542,14544,14545,14546,14550,14552,14554,14555,14558,14562,14564,14565,14568,14570,14572,14574,14575,14576,14577,14580,14582,14583,14584,14585,14588,14590,14591,14592,14594,14595,14596,14598,14600,14601,14602,14603,14604,14605,14609,14610,14612,14614,14616,14617,14620,14622,14623,14624,14625,14626,14627,14630,14632,14634,14635,14636,14638,14640,14642,14643,14644,14645,14646,14648,14650,14652,14654,14656,14657,14660,14662,14663,14664,14666,14670,14671,14672,14674,14675,14676,14677,14678,14682,14684,14685,14686,14688,14689,14690,14692,14693,14694,14696,14697,14699,14700,14702,14703,14704,14705,14706,14709,14710,14711,14712,14714,14715,14716,14718,14720,14722,14724,14725,14728,14729,14730,14732,14734,14735,14736,14737,14738,14740,14742,14743,14744,14745,14747,14748,14749,14750,14751,14752,14754,14756,14758,14761,14762,14763,14764,14765,14767,14768,14769,14770,14772,14773,14774,14776,14777,14780,14782,14783,14784,14785,14786,14787,14788,14790,14791,14792,14794,14795,14796,14798,14800,14801,14802,14803,14804,14805,14806,14808,14810,14812,14813,14814,14815,14816,14817,14820,14822,14823,14824,14825,14826,14830,14831,14832,14834,14835,14836,14837,14838,14840,14842,14843,14844,14845,14846,14848,14849,14850,14852,14853,14854,14856,14857,14858,14860,14862,14863,14864,14865,14866,14867,14870,14872,14873,14874,14875,14876,14878,14880,14882,14883,14884,14885,14887,14888,14889,14890,14892,14893,14894,14895,14896,14897,14898,14900,14902,14903,14904,14905,14906,14907,14908,14909,14910,14911,14912,14914,14915,14916,14917,14918,14920,14921,14922,14923,14924,14925,14926,14928,14929,14930,14932,14933,14934,14935,14936,14937,14939,14940,14942,14943,14944,14945,14946,14947,14948,14950,14951,14952,14954,14955,14956,14958,14959,14960,14961,14962,14963,14964,14965,14966,14968,14969,14970,14972,14974,14975,14976,14977,14978,14980,14982,14983,14984,14985,14986,14987,14989,14990,14991,14992,14993,14994,14995,14996,14997,14998,15000,15002,15003,15004,15005,15006,15007,15008,15009,15010,15012,15013,15014,15016,15017,15018,15019,15020,15022,15023,15024,15025,15026,15027,15028,15030,15031,15032,15033,15034,15035,15036,15037,15038,15040,15041,15042,15044,15045,15046,15047,15048,15049,15050,15052,15053,15054,15055,15056,15057,15058,15059,15060,15061,15062,15063,15064,15065,15066,15067,15068,15069,15070,15071,15072,15074,15075,15076,15077,15078,15079,15080,15081,15082,15083,15084,15085,15086,15087,15088,15089,15090,15092,15093,15094,15095,15096,15097,15098,15099,15100,15102,15103,15104,15105,15106,15107,15108,15109,15110,15111,15112,15113,15114,15115,15116,15119,15120,15121,15122,15123,15124,15125,15126,15127,15128,15129,15130,15131,15132,15133,15134,15135,15136,15138,15140,15141,15142,15143,15144,15145,15146,15147,15148,15149,15150,15151,15152,15153,15154,15155,15157,15158,15159,15160,15161,15162,15163,15164,15165,15166,15167,15168,15169,15170,15171,15172,15173,15174,15175,15176,15177,15178,15179,15180,15181,15182,15183,15185,15186,15187,15188,15189,15190,15191,15192,15193,15194,15195,15196,15197,15198,15199,15200,15201,15202,15204,15205,15206,15207,15208,15209,15210,15211,15212,15213,15214,15215,15216,15217,15218,15219,15220,15221,15222,15223,15224,15225,15226,15227,15228,15229,15230,15231,15232,15233,15234,15235,15236,15237,15238,15239,15240,15242,15243,15244,15245,15246,15247,15248,15249,15250,15251,15252,15253,15254,15255,15256,15257,15258,15259,15260,15261,15262,15263,15264,15265,15266,15267,15268,15269,15270,15271,15272,15273,15274,15275,15276,15277,15278,15279,15280,15281,15282,15283,15284,15285,15286,15287,15288,15289,15290,15291,15292,15293,15294,15295,15296,15297,15298,15299,15300,15301,15302,15303,15304,15305,15306,15307,15308,15309,15310,15311,15312,15313,15314,15315,15316,15317,15318,15319,15320,15321,15322,15323,15324,15325,15326,15327,15328,15329,15330,15331,15332,15333,15334,15335,15336,15337,15338,15339,15340,15341,15342,15343,15344,15345,15346,15347,15348,15349,15350,15351,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> exhausted82={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12305,12306,12307,12308,12309,12310,12311,12312,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12325,12326,12328,12329,12330,12331,12332,12333,12334,12336,12338,12339,12341,12342,12343,12345,12346,12349,12350,12351,12352,12354,12355,12356,12357,12359,12360,12363,12365,12367,12368,12369,12370,12371,12373,12375,12376,12378,12379,12380,12382,12383,12385,12386,12389,12391,12392,12393,12394,12395,12396,12398,12400,12402,12405,12406,12407,12409,12411,12414,12415,12416,12417,12419,12423,12426,12427,12428,12429,12431,12432,12433,12436,12439,12440,12442,12443,12444,12446,12447,12450,12451,12452,12453,12456,12458,12459,12460,12461,12464,12467,12468,12469,12470,12471,12472,12473,12474,12475,12476,12479,12484,12485,12486,12488,12489,12490,12493,12495,12496,12498,12499,12500,12503,12504,12505,12507,12511,12512,12513,12515,12517,12518,12520,12523,12524,12526,12528,12530,12533,12534,12535,12536,12538,12539,12540,12541,12544,12545,12546,12547,12548,12550,12551,12553,12555,12558,12562,12563,12565,12567,12569,12571,12573,12575,12577,12579,12583,12587,12588,12589,12591,12592,12595,12597,12598,12601,12605,12610,12612,12613,12615,12617,12619,12621,12623,12625,12627,12630,12631,12635,12639,12641,12643,12645,12647,12649,12653,12655,12660,12663,12665,12667,12670,12671,12673,12674,12678,12682,12683,12685,12687,12693,12695,12697,12699,12702,12703,12711,12715,12717,12721,12729,12732,12733,12735,12737,12739,12743,12745,12749,12750,12751,12755,12763,12765,12775,12783,12787,12791,12805,12807,12813,12817,12823,12827,12831,12835,12847,12855,12857,12859,12865,12875,12883,12885,12889,12895,12896,12903,12909,12915,12925,12933,12935,12943,12949,12951,12955,12967,12982,12983,12990,12991,13002,13003,13005,13017,13023,13047,13053,13063,13071,13075,13095,13105,13115,13125,13143,13165,13177,13183,13223,13245,13260,13263,13311,13383,13402,13422,13423,13435,13475,13503,13504,13543,13645,13671,13723,13743,13783,13795,13835,13863,13904,13965,14031,14071,14103,14143,14152,14155,14195,14212,14224,14245,14257,14270,14297,14315,14332,14372,14383,14389,14391,14407,14423,14431,14443,14452,14463,14470,14483,14485,14503,14515,14533,14545,14550,14555,14575,14583,14585,14605,14612,14614,14623,14627,14632,14635,14652,14657,14662,14663,14671,14675,14677,14685,14697,14699,14702,14703,14704,14725,14743,14747,14749,14751,14754,14765,14767,14773,14777,14791,14795,14803,14805,14815,14823,14825,14826,14830,14843,14845,14853,14863,14867,14875,14887,14893,14897,14902,14903,14911,14915,14917,14923,14925,14932,14935,14943,14945,14947,14950,14951,14956,14961,14963,14965,14974,14977,14983,14984,14987,14989,14991,14995,14998,15004,15005,15007,15013,15017,15023,15025,15026,15027,15031,15035,15037,15041,15045,15047,15052,15055,15059,15061,15063,15065,15069,15070,15071,15075,15076,15078,15083,15085,15087,15089,15093,15094,15097,15100,15103,15104,15107,15109,15111,15115,15116,15121,15122,15123,15124,15126,15131,15135,15140,15141,15143,15144,15146,15147,15148,15149,15152,15154,15159,15161,15162,15167,15168,15170,15172,15174,15176,15178,15180,15182,15188,15189,15190,15192,15193,15197,15199,15201,15205,15208,15210,15215,15217,15218,15219,15222,15223,15228,15229,15233,15235,15236,15239,15242,15243,15244,15246,15247,15248,15255,15257,15258,15261,15263,15266,15268,15270,15271,15273,15276,15277,15278,15281,15282,15284,15285,15286,15287,15289,15290,15291,15293,15296,15299,15300,15301,15302,15304,15307,15309,15312,15313,15314,15315,15316,15317,15319,15320,15322,15323,15325,15326,15328,15329,15330,15331,15333,15335,15336,15337,15338,15339,15340,15341,15343,15345,15346,15347,15348,15349,15350,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> attempted83={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12304,12305,12306,12307,12308,12309,12310,12311,12312,12313,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12324,12325,12326,12327,12328,12329,12330,12331,12332,12333,12334,12335,12336,12337,12338,12339,12340,12341,12342,12343,12344,12345,12346,12347,12348,12349,12350,12351,12352,12353,12354,12355,12356,12357,12358,12359,12360,12361,12362,12363,12364,12365,12366,12367,12368,12369,12370,12371,12372,12373,12374,12375,12376,12377,12378,12379,12380,12381,12382,12383,12384,12385,12386,12387,12388,12389,12390,12391,12392,12393,12394,12395,12396,12397,12398,12400,12401,12402,12403,12404,12405,12406,12407,12408,12409,12410,12411,12412,12413,12414,12415,12416,12417,12418,12419,12420,12421,12422,12423,12424,12425,12426,12427,12428,12429,12430,12431,12432,12433,12434,12435,12436,12437,12438,12439,12440,12441,12442,12443,12444,12445,12446,12447,12449,12450,12451,12452,12453,12454,12455,12456,12457,12458,12459,12460,12461,12462,12463,12464,12465,12466,12467,12468,12469,12470,12471,12472,12473,12474,12475,12476,12478,12479,12480,12481,12482,12483,12484,12485,12486,12487,12488,12489,12490,12491,12492,12493,12495,12496,12497,12498,12499,12500,12501,12502,12503,12504,12505,12506,12507,12508,12509,12510,12511,12512,12513,12514,12515,12516,12517,12518,12519,12520,12521,12523,12524,12525,12526,12527,12528,12529,12530,12531,12532,12533,12534,12535,12536,12537,12538,12539,12540,12541,12543,12544,12545,12546,12547,12548,12549,12550,12551,12552,12553,12554,12555,12556,12557,12558,12560,12561,12562,12563,12564,12565,12566,12567,12568,12569,12570,12571,12572,12573,12574,12575,12576,12577,12578,12579,12580,12581,12582,12583,12584,12585,12586,12587,12588,12589,12590,12591,12592,12594,12595,12596,12597,12598,12600,12601,12602,12603,12604,12605,12606,12608,12609,12610,12612,12613,12614,12615,12616,12617,12618,12619,12620,12621,12622,12623,12624,12625,12626,12627,12628,12629,12630,12631,12632,12634,12635,12636,12638,12639,12640,12641,12642,12643,12644,12645,12646,12647,12648,12649,12650,12652,12653,12654,12655,12656,12657,12658,12660,12662,12663,12664,12665,12666,12667,12668,12669,12670,12671,12672,12673,12674,12675,12676,12677,12678,12680,12681,12682,12683,12684,12685,12686,12687,12688,12689,12690,12692,12693,12694,12695,12696,12697,12699,12700,12702,12703,12704,12705,12706,12708,12710,12711,12712,12714,12715,12716,12717,12718,12720,12721,12722,12723,12724,12725,12726,12728,12729,12730,12732,12733,12734,12735,12736,12737,12738,12739,12740,12741,12742,12743,12744,12745,12746,12747,12748,12749,12750,12751,12752,12754,12755,12756,12757,12758,12760,12762,12763,12764,12765,12768,12769,12770,12772,12773,12774,12775,12776,12777,12778,12780,12782,12783,12784,12785,12786,12787,12788,12789,12790,12791,12792,12794,12795,12796,12798,12801,12802,12803,12804,12805,12807,12808,12810,12812,12813,12814,12815,12816,12817,12820,12822,12823,12824,12825,12826,12827,12828,12830,12831,12832,12834,12835,12836,12837,12838,12840,12842,12843,12844,12845,12846,12847,12848,12850,12852,12853,12854,12855,12856,12857,12859,12860,12862,12863,12864,12865,12866,12867,12870,12872,12874,12875,12876,12877,12878,12879,12880,12882,12883,12884,12885,12886,12888,12889,12890,12892,12893,12894,12895,12896,12897,12898,12900,12902,12903,12904,12905,12906,12907,12909,12910,12911,12912,12914,12915,12916,12918,12922,12924,12925,12928,12929,12930,12932,12933,12934,12935,12936,12937,12940,12942,12943,12944,12945,12946,12948,12949,12950,12951,12952,12954,12955,12956,12958,12961,12962,12963,12964,12965,12966,12967,12968,12969,12970,12972,12974,12975,12976,12977,12980,12982,12983,12984,12985,12987,12988,12990,12991,12992,12994,12995,12996,12998,13000,13002,13003,13004,13005,13008,13009,13010,13012,13013,13014,13016,13017,13020,13022,13023,13024,13025,13026,13027,13030,13032,13034,13035,13036,13037,13038,13042,13043,13044,13045,13046,13047,13048,13050,13052,13053,13056,13057,13059,13060,13062,13063,13064,13065,13066,13068,13070,13071,13072,13074,13075,13076,13078,13082,13084,13085,13089,13090,13092,13093,13094,13095,13096,13098,13100,13102,13103,13104,13105,13109,13110,13112,13114,13115,13116,13118,13122,13124,13125,13128,13129,13130,13132,13134,13136,13137,13140,13142,13143,13144,13145,13147,13148,13150,13151,13152,13154,13155,13158,13162,13164,13165,13168,13170,13172,13173,13174,13176,13177,13180,13182,13183,13184,13185,13186,13190,13192,13194,13195,13196,13197,13198,13200,13202,13203,13204,13205,13206,13208,13210,13212,13216,13217,13220,13222,13223,13224,13226,13230,13232,13234,13236,13238,13242,13243,13244,13245,13249,13250,13252,13253,13254,13256,13260,13262,13263,13264,13269,13270,13272,13275,13276,13278,13282,13284,13285,13288,13290,13292,13296,13297,13300,13302,13304,13305,13308,13310,13311,13312,13314,13318,13322,13324,13325,13328,13330,13332,13334,13336,13340,13342,13344,13345,13350,13351,13352,13354,13356,13358,13362,13363,13364,13365,13370,13372,13376,13377,13380,13382,13383,13384,13386,13390,13392,13394,13398,13400,13402,13403,13404,13410,13412,13413,13416,13420,13422,13423,13424,13430,13432,13434,13435,13436,13438,13442,13448,13450,13452,13456,13457,13460,13462,13464,13470,13472,13474,13475,13478,13482,13485,13488,13490,13492,13494,13496,13500,13502,13503,13504,13505,13510,13511,13512,13514,13518,13522,13524,13525,13528,13530,13532,13534,13536,13537,13540,13542,13543,13544,13546,13547,13550,13552,13554,13558,13562,13563,13564,13570,13572,13576,13577,13580,13582,13583,13584,13586,13590,13592,13594,13595,13596,13598,13602,13604,13605,13606,13608,13610,13612,13616,13617,13620,13622,13624,13630,13632,13634,13635,13636,13638,13642,13644,13645,13648,13649,13650,13652,13654,13656,13660,13662,13664,13665,13669,13670,13671,13672,13674,13678,13682,13684,13685,13688,13690,13692,13694,13696,13697,13700,13702,13704,13708,13710,13711,13712,13714,13718,13720,13722,13723,13724,13728,13730,13732,13736,13737,13740,13742,13743,13744,13745,13746,13750,13752,13754,13755,13756,13758,13762,13763,13764,13765,13768,13770,13772,13776,13777,13780,13782,13783,13784,13790,13792,13794,13795,13796,13798,13802,13804,13805,13810,13812,13813,13816,13820,13822,13824,13825,13829,13830,13832,13834,13835,13838,13842,13844,13845,13848,13850,13852,13854,13856,13857,13860,13862,13863,13864,13865,13870,13871,13872,13874,13878,13882,13884,13885,13890,13892,13894,13896,13897,13900,13902,13904,13906,13910,13912,13914,13915,13918,13920,13922,13923,13924,13926,13928,13930,13932,13936,13937,13940,13942,13943,13944,13946,13950,13952,13954,13956,13958,13962,13964,13965,13969,13970,13972,13973,13974,13976,13980,13982,13984,13989,13990,13992,13995,13996,13998,14002,14004,14005,14007,14008,14010,14012,14016,14017,14020,14022,14024,14025,14028,14030,14031,14032,14034,14038,14042,14044,14045,14048,14050,14052,14054,14056,14060,14062,14064,14065,14070,14071,14072,14074,14076,14078,14082,14083,14084,14085,14090,14092,14096,14097,14100,14102,14103,14104,14106,14110,14112,14114,14118,14120,14122,14123,14124,14130,14132,14133,14136,14140,14142,14143,14144,14150,14152,14154,14155,14156,14158,14162,14168,14170,14172,14176,14177,14180,14182,14184,14190,14192,14194,14195,14198,14202,14205,14208,14210,14212,14214,14216,14220,14222,14223,14224,14225,14230,14231,14232,14234,14238,14242,14244,14245,14248,14250,14252,14254,14256,14257,14260,14262,14264,14266,14267,14270,14272,14274,14278,14282,14283,14284,14288,14290,14292,14296,14297,14300,14302,14303,14304,14306,14310,14312,14314,14315,14316,14318,14322,14324,14325,14326,14328,14330,14332,14336,14337,14340,14342,14344,14350,14352,14354,14355,14356,14358,14362,14364,14365,14368,14369,14370,14372,14374,14376,14380,14382,14383,14384,14385,14389,14390,14391,14392,14394,14398,14402,14404,14405,14407,14408,14410,14412,14414,14416,14417,14420,14422,14423,14424,14428,14430,14431,14432,14434,14435,14438,14440,14441,14442,14443,14444,14448,14450,14452,14456,14457,14460,14462,14463,14464,14465,14466,14470,14472,14474,14475,14476,14478,14480,14482,14483,14484,14485,14486,14487,14488,14490,14492,14494,14496,14497,14500,14502,14503,14504,14507,14510,14512,14514,14515,14516,14518,14522,14524,14525,14528,14529,14530,14532,14533,14534,14536,14537,14538,14540,14542,14543,14544,14545,14546,14549,14550,14551,14552,14554,14555,14558,14562,14564,14565,14566,14568,14570,14572,14574,14575,14576,14577,14580,14582,14583,14584,14585,14586,14588,14590,14591,14592,14594,14595,14596,14598,14600,14601,14602,14603,14604,14605,14608,14609,14610,14612,14614,14616,14617,14620,14622,14623,14624,14625,14626,14627,14630,14632,14634,14635,14636,14638,14640,14642,14643,14644,14645,14646,14648,14650,14652,14653,14654,14656,14657,14660,14662,14663,14664,14666,14668,14670,14671,14672,14674,14675,14676,14677,14678,14682,14684,14685,14686,14688,14689,14690,14692,14693,14694,14696,14697,14699,14700,14702,14703,14704,14705,14706,14709,14710,14711,14712,14714,14715,14716,14718,14720,14722,14723,14724,14725,14728,14729,14730,14732,14734,14735,14736,14737,14738,14740,14742,14743,14744,14745,14747,14748,14749,14750,14751,14752,14754,14756,14758,14760,14761,14762,14763,14764,14765,14767,14768,14769,14770,14772,14773,14774,14776,14777,14780,14782,14783,14784,14785,14786,14787,14788,14790,14791,14792,14794,14795,14796,14798,14800,14801,14802,14803,14804,14805,14806,14808,14810,14812,14813,14814,14815,14816,14817,14820,14822,14823,14824,14825,14826,14830,14831,14832,14834,14835,14836,14837,14838,14840,14842,14843,14844,14845,14846,14848,14849,14850,14852,14853,14854,14856,14857,14858,14859,14860,14862,14863,14864,14865,14866,14867,14869,14870,14872,14873,14874,14875,14876,14878,14880,14882,14883,14884,14885,14886,14887,14888,14889,14890,14892,14893,14894,14895,14896,14897,14898,14900,14902,14903,14904,14905,14906,14907,14908,14909,14910,14911,14912,14914,14915,14916,14917,14918,14920,14921,14922,14923,14924,14925,14926,14928,14929,14930,14932,14933,14934,14935,14936,14937,14939,14940,14942,14943,14944,14945,14946,14947,14948,14950,14951,14952,14954,14955,14956,14958,14959,14960,14961,14962,14963,14964,14965,14966,14968,14969,14970,14972,14974,14975,14976,14977,14978,14980,14982,14983,14984,14985,14986,14987,14988,14989,14990,14991,14992,14993,14994,14995,14996,14997,14998,15000,15002,15003,15004,15005,15006,15007,15008,15009,15010,15012,15013,15014,15016,15017,15018,15019,15020,15022,15023,15024,15025,15026,15027,15028,15030,15031,15032,15033,15034,15035,15036,15037,15038,15040,15041,15042,15044,15045,15046,15047,15048,15049,15050,15052,15053,15054,15055,15056,15057,15058,15059,15060,15061,15062,15063,15064,15065,15066,15067,15068,15069,15070,15071,15072,15074,15075,15076,15077,15078,15079,15080,15081,15082,15083,15084,15085,15086,15087,15088,15089,15090,15092,15093,15094,15095,15096,15097,15098,15099,15100,15102,15103,15104,15105,15106,15107,15108,15109,15110,15111,15112,15113,15114,15115,15116,15118,15119,15120,15121,15122,15123,15124,15125,15126,15127,15128,15129,15130,15131,15132,15133,15134,15135,15136,15138,15140,15141,15142,15143,15144,15145,15146,15147,15148,15149,15150,15151,15152,15153,15154,15155,15157,15158,15159,15160,15161,15162,15163,15164,15165,15166,15167,15168,15169,15170,15171,15172,15173,15174,15175,15176,15177,15178,15179,15180,15181,15182,15183,15185,15186,15187,15188,15189,15190,15191,15192,15193,15194,15195,15196,15197,15198,15199,15200,15201,15202,15204,15205,15206,15207,15208,15209,15210,15211,15212,15213,15214,15215,15216,15217,15218,15219,15220,15221,15222,15223,15224,15225,15226,15227,15228,15229,15230,15231,15232,15233,15234,15235,15236,15237,15238,15239,15240,15242,15243,15244,15245,15246,15247,15248,15249,15250,15251,15252,15253,15254,15255,15256,15257,15258,15259,15260,15261,15262,15263,15264,15265,15266,15267,15268,15269,15270,15271,15272,15273,15274,15275,15276,15277,15278,15279,15280,15281,15282,15283,15284,15285,15286,15287,15288,15289,15290,15291,15292,15293,15294,15295,15296,15297,15298,15299,15300,15301,15302,15303,15304,15305,15306,15307,15308,15309,15310,15311,15312,15313,15314,15315,15316,15317,15318,15319,15320,15321,15322,15323,15324,15325,15326,15327,15328,15329,15330,15331,15332,15333,15334,15335,15336,15337,15338,15339,15340,15341,15342,15343,15344,15345,15346,15347,15348,15349,15350,15351,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> exhausted83={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12305,12306,12307,12308,12309,12310,12311,12312,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12325,12326,12328,12329,12330,12331,12332,12333,12334,12336,12338,12339,12341,12342,12343,12345,12346,12349,12350,12351,12352,12354,12355,12356,12357,12359,12360,12363,12365,12367,12368,12369,12370,12371,12373,12375,12376,12378,12379,12380,12382,12383,12385,12386,12389,12391,12392,12393,12394,12395,12396,12398,12400,12402,12405,12406,12407,12409,12411,12414,12415,12416,12417,12419,12423,12426,12427,12428,12429,12431,12432,12433,12436,12439,12440,12442,12443,12444,12446,12447,12450,12451,12452,12453,12456,12458,12459,12460,12461,12464,12467,12468,12469,12470,12471,12472,12473,12474,12475,12476,12479,12484,12485,12486,12488,12489,12490,12493,12495,12496,12498,12499,12500,12503,12504,12505,12507,12511,12512,12513,12515,12517,12518,12520,12523,12524,12526,12528,12530,12533,12534,12535,12536,12538,12539,12540,12541,12544,12545,12546,12547,12548,12550,12551,12553,12555,12558,12562,12563,12565,12567,12569,12571,12573,12575,12577,12579,12583,12587,12588,12589,12591,12592,12595,12597,12598,12601,12605,12610,12612,12613,12615,12617,12619,12621,12623,12625,12627,12630,12631,12635,12639,12641,12643,12645,12647,12649,12653,12655,12660,12663,12665,12667,12670,12671,12673,12674,12678,12682,12683,12685,12687,12693,12695,12697,12699,12702,12703,12711,12715,12717,12721,12729,12732,12733,12735,12737,12739,12743,12745,12749,12750,12751,12755,12763,12765,12775,12783,12787,12791,12805,12807,12813,12817,12823,12827,12831,12835,12847,12855,12857,12859,12865,12875,12883,12885,12889,12895,12896,12903,12909,12915,12925,12933,12935,12943,12949,12951,12955,12967,12982,12983,12990,12991,13002,13003,13005,13017,13023,13047,13053,13063,13071,13075,13095,13105,13115,13125,13143,13165,13177,13183,13223,13245,13260,13263,13311,13383,13402,13422,13423,13435,13475,13503,13504,13543,13645,13671,13723,13743,13783,13795,13835,13863,13904,13965,14031,14071,14103,14143,14152,14155,14195,14212,14224,14245,14257,14270,14297,14315,14332,14365,14372,14383,14389,14391,14407,14423,14431,14443,14452,14463,14470,14483,14485,14503,14515,14533,14545,14550,14551,14555,14575,14583,14585,14605,14612,14614,14623,14627,14632,14635,14652,14653,14657,14662,14663,14671,14675,14677,14685,14697,14699,14702,14703,14704,14725,14743,14747,14749,14751,14754,14765,14767,14773,14777,14791,14795,14803,14805,14815,14823,14825,14826,14830,14843,14845,14853,14863,14867,14869,14875,14887,14893,14897,14902,14903,14911,14915,14917,14923,14925,14932,14935,14943,14945,14947,14950,14951,14956,14961,14963,14965,14974,14977,14983,14984,14987,14989,14991,14995,14998,15004,15005,15007,15013,15017,15023,15025,15026,15027,15031,15035,15037,15041,15045,15047,15052,15055,15059,15061,15063,15065,15069,15070,15071,15075,15076,15078,15083,15085,15087,15089,15093,15094,15097,15100,15103,15104,15107,15109,15111,15115,15116,15121,15122,15123,15124,15126,15131,15135,15140,15141,15143,15144,15146,15147,15148,15149,15152,15154,15159,15161,15162,15167,15168,15170,15172,15174,15176,15178,15180,15182,15188,15189,15190,15192,15193,15197,15199,15201,15205,15208,15210,15215,15217,15218,15219,15222,15223,15228,15229,15233,15235,15236,15239,15242,15243,15244,15246,15247,15248,15255,15257,15258,15261,15263,15266,15268,15270,15271,15273,15276,15277,15278,15281,15282,15284,15285,15286,15287,15289,15290,15291,15293,15296,15299,15300,15301,15302,15304,15307,15309,15312,15313,15314,15315,15316,15317,15319,15320,15322,15323,15325,15326,15328,15329,15330,15331,15333,15335,15336,15337,15338,15339,15340,15341,15343,15345,15346,15347,15348,15349,15350,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            auto rank=[&](int t) {
                int v=tag_values[t];
                if(filtered_rank_priority && rows.size()>=100) return !attempted83.count(v)?0:(exhausted83.count(v)?2:1);
                if(slack_rank_priority && rows.size()>=100) return !attempted82.count(v)?0:(exhausted82.count(v)?2:1);
                if(tight_rank_priority && rows.size()>=100) return !attempted81.count(v)?0:(exhausted81.count(v)?2:1);
                if(local_rank_priority && rows.size()>=100) return !attempted80.count(v)?0:(exhausted80.count(v)?2:1);
                if(rank_priority && rows.size()>=100) return !attempted79.count(v)?0:(exhausted79.count(v)?2:1);
                if(degree_hall_priority && rows.size()>=100) return deep78.count(v)?0:(!attempted78.count(v)?1:(exhausted78.count(v)?3:2));
                if(degree_hall_priority) return !attempted77.count(v)?0:(exhausted77.count(v)?2:1);
                if(reserve_priority) return !attempted76.count(v)?0:(exhausted76.count(v)?2:1);
                if(support_priority) return !attempted75.count(v)?0:(exhausted75.count(v)?2:1);
                if(hall_priority) return !all_attempted.count(v)?0:(exhausted74.count(v)?2:1);
                if(scarcity_priority) return deep_score.count(v)?0:(!all_attempted.count(v)?1:(all_exhausted.count(v)?3:2));
                return attempted.count(v)?(exhausted.count(v)?2:1):0;
            };
            // At the root both original exclusive anchors are compulsory.
            // Every solution uses one row from each with the same tag, disjoint
            // columns and an acyclic physical union. Completely enumerate
            // each Cartesian product before dropping any unsupported row.
            // Incomplete enumeration supplies neither a score nor a deletion.
            const uint64_t no_score=~uint64_t(0);
            std::vector<std::vector<int>> left(tag_stride),right(tag_stride),root_drop(tag_stride);
            std::vector<uint64_t> root_pairs(tag_stride,no_score);
            for(int h=0;h<2;++h) {
                int c=half_anchor[h];
                auto &dest=h?right:left;
                for(int j=a[c].d;j!=c;j=a[j].d) {
                    int id=a[j].row;
                    if(rows[id].half!=h) throw std::runtime_error("nonexclusive root half anchor");
                    dest[row_tag[id]].push_back(id);
                }
            }
            for(int t:schedule) {
                const auto &L=left[t],&R=right[t];
                if(static_cast<uint64_t>(L.size())*R.size()!=product(t))
                    throw std::runtime_error("root pair catalogue count mismatch");
                if(elapsed()>=seconds || root_pair_checks+product(t)>2000000) continue;
                std::vector<unsigned char> aok(L.size(),0),bok(R.size(),0);
                uint64_t good=0;
                bool aborted=false;
                for(size_t i=0;i<L.size() && !aborted;++i)
                    for(size_t j=0;j<R.size();++j) {
                        if((root_pair_checks%1024==0) && elapsed()>=seconds) {aborted=true;break;}
                        ++root_pair_checks;
                        if(pair_ok(L[i],R[j])) {aok[i]=bok[j]=1;++good;}
                    }
                if(forest.checkpoint()!=0) throw std::runtime_error("root pair forest rollback mismatch");
                if(aborted) continue;
                root_pairs[t]=good;
                ++root_pair_domains; root_compatible_pairs+=good;
                if(!good) ++root_pair_empty_tags;
                for(size_t i=0;i<L.size();++i) if(!aok[i]) root_drop[t].push_back(L[i]);
                for(size_t j=0;j<R.size();++j) if(!bok[j]) root_drop[t].push_back(R[j]);
                root_pair_unsupported_rows+=root_drop[t].size();
            }
            std::vector<int> max_half(2*tag_stride,0);
            for(size_t id=0;id<rows.size();++id) if(rows[id].half>=0) {
                int k=rows[id].half*tag_stride+row_tag[id];
                max_half[k]=std::max(max_half[k],static_cast<int>(rows[id].edges.size()));
            }
            auto span=[&](int t){return max_half[t]+max_half[tag_stride+t];};
            std::sort(schedule.begin(),schedule.end(),[&](int x,int y) {
                if(rank(x)!=rank(y)) return rank(x)<rank(y);
                if(!rank_priority && degree_hall_priority && rows.size()>=100 && rank(x)==0) {
                    int sx=deep78.at(tag_values[x]), sy=deep78.at(tag_values[y]);
                    if(sx!=sy) return sx>sy;
                }
                if(scarcity_priority && !hall_priority && rank(x)==0) {
                    int sx=deep_score.at(tag_values[x]), sy=deep_score.at(tag_values[y]);
                    if(sx!=sy) return sx>sy;
                }
                // Preserve legacy fixture order. For the actual catalogue
                // prefer fewer compatible pairs over optimistic half maxima.
                if(rows.size()>=100) {
                    if(root_pairs[x]!=root_pairs[y]) return root_pairs[x]<root_pairs[y];
                    if(product(x)!=product(y)) return product(x)<product(y);
                }
                if(span(x)!=span(y)) return span(x)>span(y);
                auto a=product(x),b=product(y);return a!=b?a<b:x<y;
            });
            const uint64_t slice=rows.size()<100?1:1024;
            auto attempt=[&](int t,uint64_t quota) {
                forced_tag=t;
                tag_best_edges=0;
                tag_slice_hit=false;
                tag_slice_limit=quota?nodes+quota:0;
                uint64_t before=nodes;
                for(int id:root_drop[t]) {hide_row(id);++root_pair_applied;}
                visit();
                tag_trials.push_back({tag_values[t],nodes-before,found?1:(stopped?(tag_slice_hit?2:3):0),tag_best_edges});
                if(found) return;
                for(auto it=root_drop[t].rbegin();it!=root_drop[t].rend();++it) {
                    restore_row(*it);++root_pair_restored;
                }
                if(root_pair_applied!=root_pair_restored) throw std::runtime_error("root half support rollback mismatch");
                if(!chosen.empty() || chosen_edges!=0 || forest.checkpoint()!=0 || tags[0]>=0 || tags[1]>=0 ||
                   std::any_of(covered.begin(),covered.end(),[](unsigned char x){return x!=0;}) ||
                   inherited_removed!=inherited_restored || promoted_columns!=demoted_columns ||
                   common_tags!=initial_common_tags)
                    throw std::runtime_error("root tag rollback mismatch");
                if(tag_slice_hit) {deferred.push_back(t);stopped=false;}
            };
            // First visit rare tags with a finite node slice. A deferred tag
            // is not exhausted; if the first pass finishes, revisit each
            // deferred tag without a local slice. Global budget always wins.
            for(int t:schedule) {
                uint64_t quota=(rank_priority && rows.size()>=100)?2048:(degree_hall_priority && rows.size()>=100 && deep78.count(tag_values[t]))?16384:((hall_priority && rows.size()>=100)?2048:((scarcity_priority && rows.size()>=100 && deep_score.count(tag_values[t]))?16384:slice));
                attempt(t,quota);if(found || stopped) break;
            }
            if(!found && !stopped)
                for(int t:deferred) {attempt(t,0);if(found || stopped) break;}
            forced_tag=-1;tag_slice_limit=0;
        }
        if(!found && (inherited_removed!=inherited_restored || promoted_columns!=demoted_columns)) throw std::runtime_error("incomplete inherited or promotion rollback");
        if(!found && common_tags!=initial_common_tags) throw std::runtime_error("incomplete midpoint rollback");
        const char* status=found?"FOUND":(stopped?"BUDGET":"EXHAUSTED");
        std::cout<<"{\"status\":\""<<status<<"\",\"nodes\":"<<nodes
                 <<",\"row_trials\":"<<trials<<",\"cycle_rejects\":"<<cycle_rejects
                 <<",\"filtered_column_evaluations\":"<<filtered_column_evaluations<<",\"tag_zero_prunes\":"<<tag_zero_prunes
                 <<",\"memo_hits\":"<<memo_hits<<",\"memo_inserts\":"<<memo_inserts
                 <<",\"cycle_lookahead_rows\":"<<cycle_lookahead_rows<<",\"cycle_zero_prunes\":"<<cycle_zero_prunes
                 <<",\"pair_checks\":"<<pair_checks<<",\"pair_removed\":"<<pair_removed
                 <<",\"pair_zero_prunes\":"<<pair_zero_prunes<<",\"pair_calls\":"<<pair_calls
                 <<",\"root_pair_checks\":"<<root_pair_checks<<",\"root_pair_domains\":"<<root_pair_domains
                 <<",\"root_compatible_pairs\":"<<root_compatible_pairs<<",\"root_pair_empty_tags\":"<<root_pair_empty_tags
                 <<",\"root_pair_unsupported_rows\":"<<root_pair_unsupported_rows<<",\"root_pair_applied\":"<<root_pair_applied
                 <<",\"root_pair_restored\":"<<root_pair_restored
                 <<",\"joint_calls\":"<<joint_calls<<",\"joint_nodes\":"<<joint_nodes
                 <<",\"joint_removed\":"<<joint_removed<<",\"joint_zero_prunes\":"<<joint_zero_prunes<<",\"joint_budget\":"<<joint_budget
                 <<",\"inherited_removed\":"<<inherited_removed<<",\"inherited_restored\":"<<inherited_restored
                 <<",\"intersection_hits\":"<<intersection_hits
                 <<",\"joint_implication_hits\":"<<joint_implication_hits
                 <<",\"promoted_columns\":"<<promoted_columns<<",\"demoted_columns\":"<<demoted_columns<<",\"closure_rounds\":"<<closure_rounds<<",\"closure_zero_prunes\":"<<closure_zero_prunes
                 <<",\"midpoint_anchor0\":"<<half_anchor[0]<<",\"midpoint_anchor1\":"<<half_anchor[1]
                 <<",\"initial_common_tags\":"<<initial_common_tags<<",\"midpoint_zero_prunes\":"<<midpoint_zero_prunes
                 <<",\"midpoint_hidden_rows\":"<<midpoint_hidden_rows<<",\"midpoint_scans\":"<<midpoint_scans
                 <<",\"promoted_branch_nodes\":"<<promoted_branch_nodes
                 <<",\"pole_hall_calls\":"<<pole_hall_calls<<",\"pole_hall_prunes\":"<<pole_hall_prunes<<",\"pole_hall_groups\":"<<pole_hall_groups
                 <<",\"degree_hall_calls\":"<<degree_hall_calls
                 <<",\"degree_hall_prunes\":"<<degree_hall_prunes
                 <<",\"degree_hall_removed\":"<<degree_hall_removed
                 <<",\"degree_hall_forced\":"<<degree_hall_forced
                 <<",\"degree_hall_reserved\":"<<degree_hall_reserved
                 <<",\"degree_hall_replays\":"<<degree_hall_replays
                 <<",\"reservation_scans\":"<<reservation_scans
                 <<",\"reservation_removed\":"<<reservation_removed
                 <<",\"matching_forced\":"<<matching_forced<<",\"matching_removed\":"<<matching_removed<<",\"matching_replays\":"<<matching_replays
                 <<",\"filtered_rank_enabled\":"<<(filtered_rank_priority?1:0)
                 <<",\"filtered_union_rows_skipped\":"<<filtered_union_rows_skipped
                 <<",\"slack_rank_enabled\":"<<(slack_rank_priority?1:0)
                 <<",\"slack_rank_checks\":"<<slack_rank_checks
                 <<",\"slack_rank_removed\":"<<slack_rank_removed
                 <<",\"slack_rank_positive_removed\":"<<slack_rank_positive_removed
                 <<",\"slack_rank_prunes\":"<<slack_rank_prunes
                 <<",\"slack_rank_min_lifts\":"<<slack_rank_min_lifts
                 <<",\"tight_rank_enabled\":"<<(tight_rank_priority?1:0)
                 <<",\"tight_rank_checks\":"<<tight_rank_checks
                 <<",\"tight_rank_removed\":"<<tight_rank_removed
                 <<",\"tight_rank_prunes\":"<<tight_rank_prunes
                 <<",\"local_rank_enabled\":"<<(local_rank_priority?1:0)
                 <<",\"local_rank_calls\":"<<local_rank_calls
                 <<",\"local_rank_prunes\":"<<local_rank_prunes
                 <<",\"local_rank_scans\":"<<local_rank_scans
                 <<",\"rank_enabled\":"<<(rank_enabled?1:0)
                 <<",\"rank_calls\":"<<rank_calls
                 <<",\"rank_prunes\":"<<rank_prunes
                 <<",\"rank_aborts\":"<<rank_aborts
                 <<",\"rank_scans\":"<<rank_scans
                 <<",\"max_physical_edges\":"<<max_physical_edges<<",\"ordered_branch_nodes\":"<<ordered_branch_nodes
                 <<",\"max_depth\":"<<max_depth<<",\"seconds\":"<<elapsed()<<",\"row_ids\":[";
        for(size_t k=0;k<chosen.size();++k) {if(k) std::cout<<',';std::cout<<chosen[k];}
        std::cout<<"],\"tag_trial_log\":[";
        for(size_t k=0;k<tag_trials.size();++k) {
            if(k) std::cout<<',';
            const auto& t=tag_trials[k];
            const char* label=t.outcome==1?"FOUND":(t.outcome==2?"DEFERRED":(t.outcome==3?"BUDGET":"EXHAUSTED"));
            std::cout<<'['<<t.tag<<','<<t.nodes<<",\""<<label<<"\"]";
        }
        std::cout<<"],\"tag_edge_coverage\":[";
        for(size_t k=0;k<tag_trials.size();++k) {
            if(k) std::cout<<',';
            std::cout<<'['<<tag_trials[k].tag<<','<<tag_trials[k].best_edges<<']';
        }
        std::cout<<"]}\n";
    }
};

int main(int argc,char**argv) {
    try {
        if(argc!=5 && argc!=6) throw std::runtime_error("usage: row_dlx problem seconds node_limit seed [edge_priority]");
        if(argc==6 && std::string(argv[5])!="0" && std::string(argv[5])!="1" && std::string(argv[5])!="2" && std::string(argv[5])!="3" && std::string(argv[5])!="4" && std::string(argv[5])!="5" && std::string(argv[5])!="6" && std::string(argv[5])!="7" && std::string(argv[5])!="8" && std::string(argv[5])!="9" && std::string(argv[5])!="10" && std::string(argv[5])!="11") throw std::runtime_error("bad edge_priority");
        double seconds=std::stod(argv[2]);
        if(!std::isfinite(seconds)||seconds<=0) throw std::runtime_error("invalid time budget");
        std::ifstream in(argv[1]);
        int nprimary,ncols,ncomp,nrows;
        if(!(in>>nprimary>>ncols>>ncomp>>nrows)||nprimary<=0||nprimary>ncols||ncomp<1||nrows<0) throw std::runtime_error("bad input header");
        std::vector<Row> rows(nrows);
        for(Row& row:rows) {
            int cols=0,arcs=0;
            if(!(in>>cols>>arcs>>row.half>>row.tag)||cols<1||cols>ncols||arcs<0||(row.half==-1?(row.tag!=-1||arcs<1):(row.half<0||row.half>1||row.tag<0))) throw std::runtime_error("bad row header");
            std::set<int> seen;
            for(int i=0,c;i<cols;++i) {
                if(!(in>>c)||c<0||c>=ncols||!seen.insert(c).second) throw std::runtime_error("bad column");
                row.columns.push_back(c);
            }
            if(std::none_of(row.columns.begin(),row.columns.end(),[&](int c){return c<nprimary;})) throw std::runtime_error("row has no primary column");
            for(int i=0,u,v;i<arcs;++i) {
                if(!(in>>u>>v)||u<0||v<0||u>=ncomp||v>=ncomp) throw std::runtime_error("bad component");
                row.edges.emplace_back(u,v);
            }
        }
        std::string junk; if(in>>junk) throw std::runtime_error("unexpected trailing input");
        if(argv[3][0]=='-'||argv[4][0]=='-') throw std::runtime_error("unsigned node limit/seed required");
        Search(nprimary,ncols,ncomp,rows,std::stoull(argv[4]),std::stoull(argv[3]),seconds,argc==6?std::stoi(argv[5]):0).run();
    } catch(const std::exception& e) {std::cerr<<e.what()<<'\n';return 1;}
}
