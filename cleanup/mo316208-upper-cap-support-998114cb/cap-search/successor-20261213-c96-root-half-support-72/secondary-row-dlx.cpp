// Directed chain components are paths. With single-use endpoint slots, adding an
// edge within a connected component is exactly the operation closing a cycle.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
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
    int tags[2]={-1,-1};
    std::vector<int> tag_values, row_tag, half_counts, tagged_counts;
    int tag_stride=0;
    // A forced tag represents one disjoint root partition, not a chosen row.
    int forced_tag=-1;
    uint64_t tag_slice_limit=0;
    bool tag_slice_hit=false;
    struct TagTrial {int tag; uint64_t nodes; int outcome;};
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
    void visit() {
        if ((limit && nodes>=limit) || elapsed()>=seconds) {stopped=true; return;}
        if(tag_slice_limit && nodes>=tag_slice_limit) {stopped=true;tag_slice_hit=true;return;}
        ++nodes; max_depth=std::max(max_depth,chosen.size());
        if (!a[0].r) {if ((tags[0]<0)!=(tags[1]<0)) return; found=true; return;}
        std::string key;
        if(rows.size()<100) {
            key=state_key();
            if(failed.find(key)!=failed.end()) {++memo_hits; return;}
        }
        int c=0;
        std::vector<int> eligible,hidden,promoted;
        auto rollback_local=[&]() {
            for(auto it=hidden.rbegin();it!=hidden.rend();++it) restore_row(*it);
            for(auto it=promoted.rbegin();it!=promoted.rend();++it) demote(*it);
        };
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
        if(c>original_primary) ++promoted_branch_nodes;
        cover(c);
        for(int i=a[c].d;i!=c;i=a[i].d) {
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
                for(int j=a[i].r;j!=i;j=a[j].r) cover(a[j].col);
                visit();
                if(found) return;
                for(int j=a[i].l;j!=i;j=a[j].l) uncover(a[j].col);
                chosen.pop_back();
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
           uint64_t budget,double wall)
      : a(ncols+1), count(ncols+1), rows(catalogue), forest(ncomp), limit(budget), seconds(wall) {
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
            const std::set<int> attempted={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12304,12305,12306,12307,12308,12309,12310,12311,12312,12313,12314,12315,12316,12317,12318,12319,12320,12321,12322,12325,12326,12327,12328,12329,12331,12333,12334,12335,12336,12338,12339,12340,12341,12342,12343,12344,12346,12348,12349,12350,12351,12352,12353,12356,12357,12358,12359,12360,12361,12362,12363,12364,12367,12369,12370,12372,12373,12375,12376,12378,12379,12381,12382,12385,12387,12388,12389,12390,12391,12392,12393,12394,12395,12396,12398,12400,12401,12403,12404,12406,12407,12412,12414,12416,12417,12418,12420,12421,12424,12427,12428,12432,12433,12435,12438,12440,12441,12442,12443,12444,12447,12451,12455,12457,12458,12459,12465,12467,12468,12469,12472,12474,12475,12476,12478,12479,12480,12484,12485,12489,12493,12495,12498,12499,12502,12503,12506,12507,12512,12516,12517,12520,12521,12523,12524,12526,12530,12535,12536,12537,12539,12541,12544,12545,12552,12558,12562,12564,12568,12572,12573,12577,12582,12583,12588,12591,12592,12595,12597,12598,12610,12612,12615,12616,12624,12625,12630,12634,12636,12645,12660,12663,12664,12678,12682,12684,12687,12693,12703,12712,12715,12732,12754,12780,12783,12784,12802,12805,12823,12824,12835,12847,12855,12856,12875,12895,12918,12925,12967,12983,13023,13047,13063,13125,13143,13144,13183,13245,13423,13503,13543,13645,13863,13965,14007,14143,14223,14407,14423,14463,14487,14503,14555,14583,14623,14635,14675,14685,14725,14744,14758,14767,14768,14792,14810,14830,14860,14863,14864,14875,14882,14887,14902,14912,14918,14928,14930,14932,14936,14943,14945,14950,14954,14965,14970,14974,14983,14984,14989,14990,14995,14998,15002,15004,15007,15008,15017,15022,15024,15026,15032,15035,15042,15045,15046,15050,15052,15056,15062,15063,15064,15070,15072,15074,15076,15078,15080,15085,15087,15088,15089,15092,15094,15098,15100,15103,15104,15109,15110,15112,15114,15121,15123,15126,15128,15132,15135,15140,15142,15144,15146,15148,15149,15152,15154,15155,15158,15160,15162,15164,15167,15170,15171,15172,15174,15175,15176,15177,15178,15179,15180,15181,15185,15186,15188,15189,15190,15193,15195,15197,15198,15199,15201,15202,15204,15207,15209,15212,15215,15218,15220,15221,15223,15226,15232,15233,15234,15235,15238,15240,15242,15243,15244,15246,15247,15248,15250,15254,15256,15258,15262,15263,15266,15267,15268,15269,15270,15272,15274,15276,15278,15279,15280,15281,15282,15283,15285,15287,15288,15289,15290,15291,15292,15293,15294,15296,15297,15298,15299,15300,15302,15304,15305,15306,15307,15308,15309,15310,15311,15314,15315,15316,15317,15318,15319,15321,15322,15323,15325,15326,15327,15328,15329,15330,15332,15333,15335,15336,15337,15339,15340,15341,15342,15343,15344,15345,15346,15348,15349,15350,15351,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            const std::set<int> exhausted={12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,12301,12302,12303,12305,12306,12307,12308,12309,12310,12311,12312,12314,12315,12316,12317,12318,12319,12320,12321,12322,12325,12326,12328,12329,12331,12333,12334,12336,12338,12339,12341,12342,12343,12346,12349,12350,12351,12352,12356,12357,12359,12360,12363,12367,12369,12370,12373,12375,12376,12378,12379,12382,12385,12389,12391,12392,12393,12394,12395,12396,12398,12400,12406,12407,12414,12416,12417,12427,12428,12432,12433,12440,12442,12443,12444,12447,12451,12458,12459,12467,12468,12469,12472,12474,12475,12476,12479,12484,12485,12489,12493,12495,12498,12499,12503,12507,12512,12517,12520,12523,12524,12526,12530,12535,12536,12539,12541,12544,12545,12558,12562,12573,12577,12583,12588,12591,12592,12595,12597,12598,12610,12612,12615,12625,12630,12645,12660,12663,12678,12682,12687,12693,12703,12715,12732,12783,12805,12823,12835,12847,12855,12875,12895,12925,12967,12983,13023,13047,13063,13125,13143,13183,13245,13423,13503,13543,13645,13863,13965,14143,14407,14423,14463,14503,14555,14583,14623,14635,14675,14685,14725,14767,14830,14863,14875,14887,14902,14932,14943,14945,14950,14965,14974,14983,14984,14989,14995,14998,15004,15007,15017,15026,15035,15045,15052,15063,15070,15076,15078,15085,15087,15089,15094,15100,15103,15104,15109,15121,15123,15126,15135,15140,15144,15146,15148,15149,15152,15154,15162,15167,15170,15172,15174,15176,15178,15180,15188,15189,15190,15193,15197,15199,15201,15215,15218,15223,15233,15235,15242,15243,15244,15246,15247,15248,15258,15263,15266,15268,15270,15276,15278,15281,15282,15285,15287,15289,15290,15291,15293,15296,15299,15300,15302,15304,15307,15309,15314,15315,15316,15317,15319,15322,15323,15325,15326,15328,15329,15330,15333,15335,15336,15337,15339,15340,15341,15343,15345,15346,15348,15349,15350,15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365};
            auto rank=[&](int t) {int v=tag_values[t];return attempted.count(v)?(exhausted.count(v)?2:1):0;};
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
                tag_slice_hit=false;
                tag_slice_limit=quota?nodes+quota:0;
                uint64_t before=nodes;
                for(int id:root_drop[t]) {hide_row(id);++root_pair_applied;}
                visit();
                tag_trials.push_back({tag_values[t],nodes-before,found?1:(stopped?(tag_slice_hit?2:3):0)});
                if(found) return;
                for(auto it=root_drop[t].rbegin();it!=root_drop[t].rend();++it) {
                    restore_row(*it);++root_pair_restored;
                }
                if(root_pair_applied!=root_pair_restored) throw std::runtime_error("root half support rollback mismatch");
                if(!chosen.empty() || forest.checkpoint()!=0 || tags[0]>=0 || tags[1]>=0 ||
                   std::any_of(covered.begin(),covered.end(),[](unsigned char x){return x!=0;}) ||
                   inherited_removed!=inherited_restored || promoted_columns!=demoted_columns ||
                   common_tags!=initial_common_tags)
                    throw std::runtime_error("root tag rollback mismatch");
                if(tag_slice_hit) {deferred.push_back(t);stopped=false;}
            };
            // First visit rare tags with a finite node slice. A deferred tag
            // is not exhausted; if the first pass finishes, revisit each
            // deferred tag without a local slice. Global budget always wins.
            for(int t:schedule) {attempt(t,slice);if(found || stopped) break;}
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
                 <<",\"max_depth\":"<<max_depth<<",\"seconds\":"<<elapsed()<<",\"row_ids\":[";
        for(size_t k=0;k<chosen.size();++k) {if(k) std::cout<<',';std::cout<<chosen[k];}
        std::cout<<"],\"tag_trial_log\":[";
        for(size_t k=0;k<tag_trials.size();++k) {
            if(k) std::cout<<',';
            const auto& t=tag_trials[k];
            const char* label=t.outcome==1?"FOUND":(t.outcome==2?"DEFERRED":(t.outcome==3?"BUDGET":"EXHAUSTED"));
            std::cout<<'['<<t.tag<<','<<t.nodes<<",\""<<label<<"\"]";
        }
        std::cout<<"]}\n";
    }
};

int main(int argc,char**argv) {
    try {
        if(argc!=5) throw std::runtime_error("usage: row_dlx problem seconds node_limit seed");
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
        Search(nprimary,ncols,ncomp,rows,std::stoull(argv[4]),std::stoull(argv[3]),seconds).run();
    } catch(const std::exception& e) {std::cerr<<e.what()<<'\n';return 1;}
}
