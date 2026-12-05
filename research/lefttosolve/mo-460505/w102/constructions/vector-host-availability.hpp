// A three-space H is feasible only if every noncollinear triple in H+t has
// its complete mandatory plane fragment in H+t. Apply this to all plane classes.
struct HostRequirements {
 using Key = long long;
 unordered_map<int,Key> one,two;
 static int proj(int x){return min(x,int(neg[x]));}
 static int twoKey(int a,int b){
  int p[4]={proj(a),proj(b),proj(add[a][b]),proj(sub[a][b])};
  sort(p,p+4);return p[0]*n+p[1];
 }
 static vector<int> span(const vector<int>& X,int maxdim=3){
  vector<int>B{0};for(int x:X)if(find(B.begin(),B.end(),x)==B.end()){
   int old=B.size();for(int k=0;k<old;++k){B.push_back(add[B[k]][x]);B.push_back(sub[B[k]][x]);}
   if(B.size()>(maxdim==3?27:9))break;
  }sort(B.begin(),B.end());return B;
 }
 static Key key(const vector<int>& B){
  const int a=B[1];int b=0,c=0;for(int x:B)if(x!=0&&x!=a&&x!=neg[a]){b=x;break;}
  auto G=span({a,b});for(int x:B)if(!binary_search(G.begin(),G.end(),x)){c=x;break;}
  return (1LL*a*n+b)*n+c;
 }
 static void set_constraint(unordered_map<int,Key>& m,int key,Key H){
  auto [it,ok]=m.emplace(key,H);if(!ok&&it->second!=H)it->second=-1;
 }
 static bool allowed(const unordered_map<int,Key>& m,int id,Key H){
  auto it=m.find(id);return it==m.end()||it->second==H;
 }
 void observe(const short* D,const vector<short>& X){
  if(X.size()<4)return;vector<int>B=span(vector<int>(X.begin(),X.end()));if(B.size()<27)return;
  Key H=B.size()==27?key(B):-1;
  for(int i=0;i<(int)X.size();++i)for(int j=0;j<i;++j)for(int k=0;k<j;++k){
   int x=X[i],y=X[j],z=X[k];if(!nonlinear(D,x,y,z))continue;
   int a=sub[y][x],b=sub[z][x];
   if(proj(a)==proj(b))set_constraint(one,proj(a),H);
   else set_constraint(two,twoKey(a,b),H);
  }
 }
 int check(const short* D,int*w){
  vector<vector<int>> supports;
  array<bool,n> handled{};
  for(int d=1;d<n;++d)if(D[d]>0&&!handled[d]){
   auto B=span({d,D[d]});supports.push_back(B);
   for(int x:B)if(x&&D[x]==D[d])handled[x]=true;
  }
  int least=1000,worst=0;
  for(int g=0;g<(int)supports.size();++g){
   const auto& G=supports[g];array<bool,n> used{};for(int h:G)used[h]=true;
   int ct=0;
   for(int v=1;v<n;++v)if(!used[v]){
    auto H=span({G[1],G[2]==neg[G[1]]?G[3]:G[2],v});
    if(H.size()!=27)abort();
    for(int h:H)used[h]=true;
    Key K=key(H);bool ok=true;vector<int>dirs;
    for(int x:H)if(x&&x<neg[x]){if(!allowed(one,x,K)){ok=false;break;}
     for(int y:dirs)if(!allowed(two,twoKey(x,y),K)){ok=false;break;}
     if(!ok)break;dirs.push_back(x);}
    if(!ok)continue;
    for(const auto& L:supports){int common=0;for(int x:L)common+=binary_search(H.begin(),H.end(),x);
     if(common>1&&common<9){ok=false;break;}}
    if(!ok)continue;
    int sh=0;for(int x:dirs)if(!D[x])++sh;
    if(sh<=4)++ct;
   }
   if(ct<least){least=ct;worst=g;}if(!ct)break;
  }
  w[2]=least;w[3]=worst;w[4]=one.size();w[5]=two.size();return least?0:7;
 }
};
