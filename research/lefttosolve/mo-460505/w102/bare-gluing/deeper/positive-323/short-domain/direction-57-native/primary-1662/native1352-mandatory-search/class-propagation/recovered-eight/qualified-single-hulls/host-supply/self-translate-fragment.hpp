// Search for a physical obstruction to the intersection of a fragment plane and a translate.
struct TranslationWitness {
    int mark=-1, shift=0, separator=-1, exterior=-1;
    vector<int> common;
};
TranslationWitness forbiddenTranslate(const vector<vector<int>>& added,
        const vector<vector<int>>& basePoints, const vector<uint8_t>& mask, const vector<int>& assumed) {
    for(int m=0;m<M;m++) {
        if(added[m].empty())continue;
        vector<int> pts=basePoints[m];for(int v:added[m])pts.push_back(v%N);
        vector<vector<int>> common(N);
        for(int x:pts)for(int y:pts)if(x!=y) {
            int delta=sumv[x][negv[y]];
            if(delta<negv[delta])common[delta].push_back(x);
        }
        for(int r=1;r<N;r++) {
            auto& overlap=common[r];if(overlap.size()<3)continue;
            int s=-1,e=-1;
            for(int x:pts) {
                for(int h:{r,negv[r]}) {
                    int t=sumv[x][h];if(flags[m*N+t]==2){s=x;e=t;break;}
                }
                if(s>=0)break;
            }
            if(s<0)continue;
            unsigned used=4;
            if(overlap.size()==3) {
                int x=overlap[0],y=overlap[1],z=overlap[2],total=sumv[sumv[x][y]][z];
                bool impossible=false;
                for(auto [a,b]:{make_pair(x,y),make_pair(y,z),make_pair(z,x)}) {
                    int d=sumv[a][negv[b]];d=min(d,negv[d]);int at=d*N+total;
                    if((fixedSum[d]>=0 && fixedSum[d]!=total) || (assumed[d]>=0 && assumed[d]!=total)
                      || (mask[at/8]&(1<<(at%8))))impossible=true;
                }
                if(!impossible)continue;
                used=3;
            }
            return {m,r,s,e,vector<int>(overlap.begin(),overlap.begin()+used)};
        }
    }
    return {};
}
