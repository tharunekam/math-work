#define main quotient_driver
#include "quotients.cpp"
#undef main
int main(){
    vector<Row> rows;
    for(int code=0;code<3125;++code){
        int t=code,first=0;Row r{},absr{};
        for(int i=0;i<5;++i){r[i]=t%5-2;t/=5;if(!first)first=r[i];absr[i]=abs(r[i]);}
        sort(absr.begin(),absr.end());
        if(first>0&&(absr==Row{0,0,1,1,2}||absr==Row{0,1,1,2,2}||absr==Row{1,1,1,1,2}))rows.push_back(r);
    }
    long long normalized=0,total4=0,precovered=0,calls=0;auto start=chrono::steady_clock::now();
    for(int a=1;a<=99;a+=2)for(int b=a+2;b<=99;b+=2)for(int c=b+2;c<=99;c+=2)
    for(int d=c+2;d<=99;d+=2)for(int e=d+2;e<=99;e+=2){
        if(gcd(gcd(a,b),gcd(c,gcd(d,e)))!=1)continue;
        ++normalized;vector<Row>match;
        for(const auto&r:rows)if(a*r[0]+b*r[1]+c*r[2]+d*r[3]+e*r[4]==0)match.push_back(r);
        if(match.size()<4)continue;
        vector<vector<long long>> basis;
        for(auto r:match){
            vector<long long>v(r.begin(),r.end());
            for(auto u:basis){
                int i=0;while(!u[i])++i;
                auto x=v[i],y=u[i];for(int j=0;j<5;++j)v[j]=y*v[j]-x*u[j];
                long long g=0;for(auto z:v)g=gcd(g,abs(z));if(g)for(auto&z:v)z/=g;
            }
            if(!all_of(v.begin(),v.end(),[](auto v){return !v;}))basis.push_back(v);
            if(basis.size()==4)break;
        }
        if(basis.size()!=4)continue;
        Sample sample;sample.d={a,b,c,d,e};if(!diss(sample.d))continue;
        ++total4;
        if(e<=63){++precovered;continue;}
        ++calls;if(sample.run()){cout<<"HIT ";for(int v:sample.witness)cout<<v<<" ";cout<<endl;return 0;}
    }
    cout<<"row_count="<<rows.size()<<" primitive_distinct_odd_bases="<<normalized<<" rank4_dissociated="<<total4<<" prior_basis_coverage="<<precovered<<" extra_complete_extension_checks="<<calls<<" hit=0 seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    return 0;
}
