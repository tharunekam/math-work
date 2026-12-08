#define main base_main
#include "component-base.cpp"
#undef main
vector<array<int,5>> norm(vector<Component> v){vector<array<int,5>> a;for(auto c:v)a.push_back({c.area,c.x0,c.x1,c.y0,c.y1});sort(a.begin(),a.end());return a;}
vector<Component> bfs(B b){vector<Component> out;for(int y=0;y<S;y++)for(int x=0;x<S;x++)if(cell(b,x,y)){
 vector<pair<int,int>> q{{x,y}};b[y][x/64]^=bit(x%64);Component c{0,x,x+1,y,y+1};
 for(size_t i=0;i<q.size();i++){auto [u,v]=q[i];c.area++;c.x0=min(c.x0,u);c.x1=max(c.x1,u+1);c.y0=min(c.y0,v);c.y1=max(c.y1,v+1);for(auto [a,d]:{pair{u+1,v},pair{u-1,v},pair{u,v+1},pair{u,v-1}})if(cell(b,a,d)){b[d][a/64]^=bit(a%64);q.push_back({a,d});}}
 out.push_back(c);
 }return out;}
bool brute(const vector<pair<int,U>>& cs,U rem,size_t i,vector<int>& sums){if(!rem){for(size_t j=0;j<cs.size();j++)if(sums[j]!=cs[j].first)return false;return true;}int k=low(rem),n=labels[k],a=n*(n+1);for(size_t j=0;j<cs.size();j++)if((cs[j].second&bit(k))&&sums[j]+a<=cs[j].first){sums[j]+=a;if(brute(cs,rem^bit(k),i+1,sums))return true;sums[j]-=a;}return false;}
int main(){
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 mt19937_64 g(202612082237ULL);int multi=0,feasible=0;
 for(int i=0;i<1000;i++){B b{};int w=1+g()%32,h=1+g()%32,x0=g()%(S-w+1),y0=g()%(S-h+1);for(int y=0;y<h;y++)for(int x=0;x<w;x++)if(g()%4)b[y+y0][(x+x0)/64]|=bit((x+x0)%64);assert(norm(freeComponents(b))==norm(bfs(b)));}
 for(int i=0;i<1000;i++){B b{};labels.clear();for(int j=0;j<8;j++)labels.push_back(1+g()%15);U rem=g()&255;for(U m=rem;m;m&=m-1){int j=low(m),n=labels[j],w=n+g()%2,h=2*n+1-w;flip(b,{n,22*j+int(g()%5),int(g()%(S-h+1)),w,h});}auto cs=freeComponents(b);assert(norm(cs)==norm(bfs(b)));multi+=cs.size()>1;assert(componentLine(b,rem));}
 for(int i=0;i<5000;i++){labels.clear();for(int j=0;j<8;j++)labels.push_back(1+g()%8);U rem=g()&255;vector<pair<int,U>> cs;for(int j=0;j<2+i%3;j++)cs.push_back({2*int(g()%40+1),g()&rem});if(i%2){for(auto &c:cs)c.first=0;for(U m=rem;m;m&=m-1){int k=low(m),j=g()%cs.size(),n=labels[k];cs[j].first+=n*(n+1);cs[j].second|=bit(k);}}cs.erase(remove_if(cs.begin(),cs.end(),[](auto c){return c.first==0;}),cs.end());vector<int>sums(cs.size());bool a=brute(cs,rem,0,sums),b=componentAllocation(cs,0,rem,areaTable());assert(a==b);feasible+=a;}
 cout<<"component_extraction=2000 positive_boards=1000 disconnected_positive="<<multi<<" allocation_oracle=5000 feasible="<<feasible<<"\n";
}
