from pathlib import Path
s=Path('single_replay.cpp').read_text()
s=s[:s.index(' B S=F|C;Pt sp=points(S);')]
s=s.replace('struct Ans{string status;int domain,a,x;};','struct Ans{string status;int domain,rosters,rounds,remaining;};').replace('{"base",0,0,0}', '{"base",0,0,0,0}')
s+=''' int init=C.count();B S=F|C;vector<array<int,3>> ro[6];B outside[6];bool active[6]={};int total=0;
 for(int ai=0;ai<6;ai++){int a=A[ai];bool fixed=true;B cover=AB;for(E e:labels)if(e.first==ai||e.second==ai){if(!hi.count(e)){fixed=false;break;}cover|=H[hi[e]].h;}if(!fixed)continue;active[ai]=true;B X=S&~cover;outside[ai]=X;Pt sp=points(X);set<Pt> hset;set<array<int,3>> rs;
  for(int i=0;i<(int)sp.size();i++)for(int j=0;j<i;j++){B h=plane(a,sp[i],sp[j]);if(h.count()!=13||(h&AB).count()!=1||h[p]||(h&P0).any())continue;auto hp=points(h);if(!hset.insert(hp).second)continue;B req=h&F;bool ok=true;for(auto &g:H){B it=h&g.h;if(it.count()>1){ok=false;break;}req|=it;}if(!ok)continue;for(int q:hp)for(auto [b,x]:O[q]){req[b]=1;req[x]=1;}if((req&~(h&S)).any()||req.count()>4)continue;
   // Independently enumerate the three non-A shorts directly from the plane.
   Pt z=points(h&X);for(int i1=0;i1<(int)z.size();i1++)for(int j1=0;j1<i1;j1++)for(int k1=0;k1<j1;k1++){B r;r[a]=r[z[i1]]=r[z[j1]]=r[z[k1]]=1;if((req&~r).any()||!cap(r))continue;ok=true;for(int t:{z[i1],z[j1],z[k1]})if(C[t]){if((sb(p,t)&h).any()){ok=false;break;}for(int b:A)if(b!=a&&(sb(b,t)&h).any()){ok=false;break;}if(!ok)break;}if(ok)rs.insert({z[k1],z[j1],z[i1]});}
  }ro[ai].assign(rs.begin(),rs.end());total+=ro[ai].size();}
 for(int round=1;;round++){S=F|C;B next=C;for(int ai=0;ai<6;ai++)if(active[ai]){B support;for(auto r:ro[ai])if(S[r[0]]&&S[r[1]]&&S[r[2]])for(int x:r)support[x]=1;if((outside[ai]&F&~support).any())return {"known",init,total,round,(int)C.count()};if(support.count()<21)return {"capacity",init,total,round,(int)C.count()};next&=~(outside[ai]&~support);}if(next==C)return {"pass",init,total,round,(int)C.count()};C=next;if((F|C).count()<37)return {"total",init,total,round,(int)C.count()};for(auto&h:H)if(((F|C)&h.h).count()<4)return {"pair",init,total,round,(int)C.count()};}
}
int main(){init();ifstream in("connected-input.txt"),prior("single-replay.log");int ri,p,ri2,p2,d,a,x;string status;map<string,int>cnt;while(in>>ri){array<int,7>s,L,Y,Y2;for(int&x:s)in>>x;for(int&x:L)in>>x;for(int&x:Y)in>>x;in>>p;prior>>ri2;for(int&x:Y2)prior>>x;prior>>p2>>status>>d>>a>>x;if(ri!=ri2||p!=p2||Y!=Y2)return 1;if(status!="pass")continue;auto r=test(s,L,Y,p);cnt[r.status]++;cout<<ri;for(int x:Y)cout<<' '<<x;cout<<' '<<p<<' '<<r.status<<' '<<r.domain<<' '<<r.rosters<<' '<<r.rounds<<' '<<r.remaining<<endl;}for(auto [s,n]:cnt)cerr<<s<<' '<<n<<endl;}
'''
Path('prop_replay.cpp').write_text(s)
