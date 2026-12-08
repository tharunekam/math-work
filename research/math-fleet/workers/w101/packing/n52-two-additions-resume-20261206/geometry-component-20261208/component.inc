// Exact connected-component areas and bounding boxes using horizontal bands.
struct Component {int area,x0,x1,y0,y1;};
vector<Component> freeComponents(const B& b){
 vector<Component> v;vector<int> parent,prev,next;
 auto root=[&](int j){while(parent[j]!=j){parent[j]=parent[parent[j]];j=parent[j];}return j;};
 for(int y=0;y<S;){int end=y+1;while(end<S&&b[end]==b[y])++end;
  next.clear();int start=-1;
  for(int k=0;k<4;k++){
   U tr=b[y][k]^((b[y][k]<<1)|(k?b[y][k-1]>>63:0));
   while(tr){int x=64*k+low(tr);tr&=tr-1;if(x>S)break;if(start<0)start=x;else{
    int j=v.size();v.push_back({(x-start)*(end-y),start,x,y,end});parent.push_back(j);next.push_back(j);start=-1;
   }}
  }
  assert(start<0);size_t a=0,c=0;
  while(a<prev.size()&&c<next.size()){
   int p=prev[a],q=next[c];auto l=v[p],r=v[q];
   if(max(l.x0,r.x0)<min(l.x1,r.x1)){int rp=root(p),rq=root(q);if(rp!=rq)parent[rq]=rp;}
   if(l.x1<=r.x1)++a;else ++c;
  }
  prev.swap(next);y=end;
 }
 vector<Component> out;vector<int> index(v.size(),-1);
 for(int i=0;i<(int)v.size();i++){int j=root(i);auto a=v[i];if(index[j]<0){index[j]=out.size();out.push_back(a);}else{
  auto &c=out[index[j]];c.area+=a.area;c.x0=min(c.x0,a.x0);c.x1=max(c.x1,a.x1);c.y0=min(c.y0,a.y0);c.y1=max(c.y1,a.y1);
 }}
 return out;
}
static vector<int> componentAreaLabels,componentAreaTable;
const vector<int>& areaTable(){
 if(componentAreaLabels!=labels){componentAreaLabels=labels;componentAreaTable.assign(bit(labels.size()),0);for(U m=1;m<componentAreaTable.size();m++){int n=labels[low(m)];componentAreaTable[m]=componentAreaTable[m&(m-1)]+n*(n+1);}}
 return componentAreaTable;
}
bool componentAllocation(vector<pair<int,U>>& cs,size_t i,U rem,const vector<int>& areas){
 if(i==cs.size())return !rem;
 if(i+1==cs.size())return areas[rem]==cs[i].first&&(rem&~cs[i].second)==0;
 U avail=rem&cs[i].second;
 for(U m=avail;m;m=(m-1)&avail)if(areas[m]==cs[i].first&&componentAllocation(cs,i+1,rem^m,areas))return true;
 return false;
}
static U componentSplits=0,componentRejects=0;
bool componentLine(const B& b,U rem){
 auto cs=freeComponents(b);if(cs.size()<=1)return true;++componentSplits;
 const auto& areas=areaTable();vector<pair<int,U>> eligible;
 for(auto c:cs){U mask=0;int w=c.x1-c.x0,h=c.y1-c.y0;
  for(U m=rem;m;m&=m-1){int j=low(m),n=labels[j];if((w>=n&&h>=n+1)||(w>=n+1&&h>=n))mask|=bit(j);}
  if(!mask||areas[mask]<c.area){++componentRejects;return false;}eligible.push_back({c.area,mask});
 }
 sort(eligible.begin(),eligible.end(),[](auto a,auto b){return pop(a.second)<pop(b.second)||(pop(a.second)==pop(b.second)&&a.first<b.first);});
 if(!componentAllocation(eligible,0,rem,areas)){++componentRejects;return false;}return true;
}
