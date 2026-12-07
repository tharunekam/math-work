struct ResidualSigns {
    static constexpr int boundary=17;
    using K=std::array<int,4>;
    struct Hash {size_t operator()(const K &k)const{
        size_t h=1;for(int x:k)h=(h^x)*0xd6e8feb86659fd93ULL;return h;
    }};
    std::array<std::unordered_set<K,Hash>,4> prefix;
    std::unordered_map<K,std::vector<unsigned>,Hash> index;
    Seq a{},inverse{},goal{};
    int last=0,visits=0,divinv[8]{};
    int mod(long long x){int v=x%P;return v<0?v+P:v;}
    int ghost(int n){
        long long v=0;for(int j=1;j<=n;j++)v+=static_cast<long long>(j)*a[j]*inverse[n-j];
        return mod(v);
    }
    void update(int n){
        int v=0;for(int j=1;j<=n;j++)v-=a[j]*inverse[n-j];
        inverse[n]=mod(v);
    }
    ResidualSigns(){
        for(int w:{2,3,5,7})for(int j=0;j<w;j++)if((P*j+1)%w==0)divinv[w]=(P*j+1)/w;
        a[0]=inverse[0]=1;
        // Explicitly enumerate complete words; the independent main program
        // uses the recurrence for inverse-series coefficients.
        for(unsigned bits=0;bits<(1U<<boundary);bits++){
            K k{};int pos=0;
            for(int n=1;n<=boundary;n++){
                a[n]=1-2*int((bits>>(n-1))&1U);update(n);
                if(std::gcd(n,210)==1){
                    k[pos++]=ghost(n);
                    if(pos<4)prefix[pos].insert(k);
                }
            }
            index[k].push_back(bits);
        }
    }
    bool grow(int n){
        if(n>last)return true;
        if(++visits>100000)return true; // A relaxed branch retains the candidate.
        for(int s:{-1,1}){
            a[n]=s;update(n);
            if(goal[n]>=0&&ghost(n)!=goal[n])continue;
            if(grow(n+1))return true;
        }
        return false;
    }
    bool compatible(int w,int h,const Seq& diff){
        K k{};int pos=0;last=0;
        for(int j=1;j<=h/w;j++){
            if(std::gcd(j,210)>1){goal[j]=-1;continue;}
            goal[j]=mod(static_cast<long long>(diff[w*j])*divinv[w]);last=j;
            if(j<=boundary)k[pos++]=goal[j];
        }
        if(!pos)return true;if(pos<4)return prefix[pos].count(k);
        auto t=index.find(k);if(t==index.end())return false;
        if(last==boundary)return true;visits=0;
        for(auto mask:t->second){
            for(int j=1;j<=boundary;j++){
                a[j]=1-2*int((mask>>(j-1))&1U);update(j);
            }
            if(grow(boundary+1))return true;
        }
        return false;
    }
};
