// Necessary ownership and light capacity for known signed columns.
struct Conflicts {
    struct Edge {int h,u;};
    vector<Edge> edges;
    vector<pair<int,int>> clauses;
    array<int,18> internal{}, known{};
    array<array<unsigned,5>,18> pairable{};
    array<int,5> missed{};
    array<int,18> denied{};
    array<int,5> highPairs{};
    vector<int> initial;
    const Model &M;
    const array<int,18> &x;
    const Add &G;
    bool impossible=false;
    Conflicts(const Model& model,const array<int,18>& points,const Add& field,const array<unsigned char,6561>&ordinary):
      M(model),x(points),G(field) {
        bool done[18][18]={};
        array<int,6561> first{};first.fill(-1);
        map<int,vector<int>> more;
        for(const auto& q:M.blocks)for(int u:q){
            internal[u]++;
            for(int h:q)if(h<5){known[u]|=1<<h;}
        }
        for(int h=0;h<5;h++)for(int u=h+1;u<18;u++){
            if(M.covered[h][u])continue;
            int n=edges.size();edges.push_back({h,u});bool need=false;
            for(int p:{G.add(x[h],x[u]),G.add(x[h],G.opp[x[u]])}){
                if(ordinary[p])need=true;
                if(first[p]>=0){
                    clauses.push_back({first[p],n});
                    auto& past=more[p];for(int v:past)clauses.push_back({v,n});past.push_back(n);
                }else first[p]=n;
            }
            if(need)initial.push_back(n);
        }
        for(int u=5;u<18;u++)for(int h=0;h<5;h++)for(int g=0;g<h;g++){
            if(M.covered[h][g] || M.covered[h][u] || M.covered[g][u])continue;
            // A nonspecified host through these three signed rays may not contain any
            // fourth signed ray: all fully signed quadrangles are already listed.
            array<int,13> plane;int k=0;plane[k++]=x[h];plane[k++]=x[g];
            plane[k++]=G.add(x[h],x[g]);plane[k++]=G.add(x[h],G.opp[x[g]]);
            plane[k++]=x[u];bool ok=true;
            for(int j=0;j<4;j++){int p=plane[j];plane[k++]=G.add(p,x[u]);plane[k++]=G.add(p,G.opp[x[u]]);}
            for(int i=0;i<13&&ok;i++){
                int v=plane[i];
                if(v==x[h]||v==x[g]||v==x[u])continue;
                // A fourth point shared with an existing complete host could be its
                // unknown weight-three short only if that host had a non-signed short.
                if(ordinary[v] || find(x.begin(),x.end(),v)!=x.end())ok=false;
            }
            if(ok){pairable[u][h]|=1<<g;pairable[u][g]|=1<<h;}
        }
    }
    bool add(Edge e){
        if(denied[e.u] & (1<<e.h))return true;
        denied[e.u]|=1<<e.h;
        if(++missed[e.h]>2)return false;
        if(e.u<5){denied[e.h]|=1<<e.u;if(++missed[e.u]>2)return false;}
        return true;
    }
    bool off(int e)const{auto q=edges[e];return (denied[q.u]>>q.h)&1;}
    bool match(int u,int mask,int slots){
        if(!mask)return true;
        if(slots<=0 || __builtin_popcount(unsigned(mask))>2*slots)return false;
        int h=__builtin_ctz(unsigned(mask));int rest=mask^(1<<h);
        if(match(u,rest,slots-1))return true;
        for(int g=0;g<5;g++)if((rest>>g&1)&&(pairable[u][h]>>g&1)&&!(denied[h]>>g&1))
            if(match(u,rest^(1<<g),slots-1))return true;
        return false;
    }
    bool search(size_t pos){
        for(;pos<clauses.size();pos++){
            auto[a,b]=clauses[pos];if(off(a)||off(b))continue;
            auto d=denied;auto m=missed;
            if(add(edges[a])&&search(pos+1))return true;denied=d;missed=m;
            if(add(edges[b])&&search(pos+1))return true;denied=d;missed=m;return false;
        }
        for(int u=5;u<18;u++){
            int mask=31&~(known[u]|denied[u]);
            if(match(u,mask,3-internal[u]))continue;
            auto d=denied;auto m=missed;
            for(int h=0;h<5;h++)if(mask>>h&1){
                if(add({h,u})&&search(pos))return true;denied=d;missed=m;
            }
            return false;
        }
        return true;
    }
    bool run(){for(int i:initial)if(!add(edges[i]))return false;return search(0);}
};
