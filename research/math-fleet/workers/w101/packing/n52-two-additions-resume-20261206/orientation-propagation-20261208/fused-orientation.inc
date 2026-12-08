// Fuse the three scanline traversals, retaining exactly the same predicates.
bool fusedOrientationLine(const B& b,U rem){
 const auto& d=cachedReach(rem);Req req{};req[0][0]=req[1][0]=1;
 auto visit=[&](const vector<int>& runs,int ax){bitset<S+1> u;u[0]=1;
  for(int n:runs)u|=u<<n;
  if((u&~d).any())return false;
  if(!disjointRuns(runs,rem))return false;
  req[ax]|=u;return true;};
 R ev{};int starts[S+1],count=0;
 for(int y=0;y<S;y++){
  if(y&&b[y]==b[y-1])continue;
  starts[count++]=y;vector<int> runs;int start=-1;
  for(int k=0;k<4;k++){
   U tr=b[y][k]^((b[y][k]<<1)|(k?b[y][k-1]>>63:0));ev[k]|=tr;
   while(tr){int x=64*k+low(tr);tr&=tr-1;if(x>S)break;if(start<0)start=x;else{runs.push_back(x-start);start=-1;}}
  }
  assert(start<0);if(!visit(runs,0))return false;
 }
 starts[count]=S;
 for(int k=0;k<4;k++)for(U m=ev[k];m;m&=m-1){int q=low(m),x=64*k+q;if(x>=S)continue;int run=0;vector<int> runs;
  for(int i=0;i<count;i++){if(b[starts[i]][k]&bit(q))run+=starts[i+1]-starts[i];else if(run){runs.push_back(run);run=0;}}
  if(run)runs.push_back(run);if(!visit(runs,1))return false;
 }
 if(!orientationClosure(req,rem)){++orientationRejects;return false;}
 return true;
}
