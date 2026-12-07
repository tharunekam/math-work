// Independent physical cap-first census for six concurrent hosts of weight 44.
function replay(){
 const assert=(x,m)=>{if(!x)throw Error(m)},mod=x=>(x%3+3)%3;
 const P=Array.from({length:27},(_,i)=>[Math.floor(i/9),Math.floor(i/3)%3,i%3]),D=[[1,0,0],[0,1,0],[0,0,1],[1,1,1]],Q=[[1,0],[0,1],[1,1],[1,2]];
 const code=a=>a.reduce((n,x)=>3*n+x,0),pc=a=>{let r=0;for(;a;a&=a-1)r++;return r;};
 function pts(m){let out=[];for(;m;m&=m-1)out.push(31-Math.clz32(m&-m));return out;}
 function cap(A){for(let i=0;i<A.length;i++)for(let j=0;j<i;j++){
  if(D.some(d=>[1,2].some(k=>d.every((v,l)=>mod(A[i][l]-A[j][l]-k*v)===0))))return false;
  for(let k=0;k<j;k++)if(A[i].every((v,l)=>mod(v+A[j][l]+A[k][l])===0))return false;
 }return true;}
 const by=Array.from({length:7},()=>[]);
 for(let u=0;u<4**9;u++){let n=u,A=[];for(let i=0;i<9;i++){let z=n%4;n=Math.floor(n/4);if(z<3)A.push(P[3*i+z]);}if(cap(A))by[A.length].push(A.reduce((m,a)=>m|(1<<code(a)),0));}
 assert(by.map(a=>a.length).join(',')==='1,27,243,864,1080,162,27','cap histogram');
 const translate=(m,t)=>pts(m).reduce((s,x)=>s|(1<<code(P[x].map((v,l)=>mod(v+P[t][l])))),0);
 const rep=by.map(a=>a.filter(m=>Array.from({length:27},(_,t)=>translate(m,t)).every(x=>m<=x)));
 assert(rep.slice(4).map(a=>a.length).join(',')==='40,6,1','translation reps');
 const H=D.map(d=>d.concat([0,0])),lift=(m,q)=>pts(m).map(x=>P[x].concat(Q[q]));
 const target=(v,q)=>{let [x,y]=v.slice(3);if(!x&&!y)return -1;const k=x||y;if(mod(k*x)!==Q[q][0]||mod(k*y)!==Q[q][1])return -1;return code(v.slice(0,3).map(t=>mod(k*t)));};
 function forbidden(A,q){let m=0;for(let i=0;i<A.length;i++)for(let j=0;j<i;j++)for(const k of [1,2]){const v=A[i].map((x,l)=>mod(x+k*A[j][l]));const p=target(v,q);if(p>=0)m|=1<<p;}return m;}
 const norm=a=>code(a.map(x=>mod(x*a.find(x=>x)))),dec=n=>Array.from({length:5},(_,i)=>Math.floor(n/3**(4-i))%3);
 const proj=Array.from({length:242},(_,i)=>i+1).filter(i=>norm(dec(i))===i),Hfull=proj.filter(p=>p%9===0),pair=Array.from({length:243},()=>[]);
 for(const a of proj)for(const b of proj)if(a!==b){const x=dec(a),y=dec(b);pair[a][b]=[norm(x.map((z,i)=>mod(z+y[i]))),norm(x.map((z,i)=>mod(z-y[i])))];}
 const graphs=Array.from({length:81},(_,i)=>{const m=Array.from({length:4},(_,j)=>Math.floor(i/3**j)%3);return Q.map(q=>{let r=0;for(let t=0;t<3;t++)r|=1<<code([t,mod(m[0]*q[0]+m[1]*q[1]),mod(m[2]*q[0]+m[3]*q[1])]);return r;});});
 let pairs=0,tests=0,caps=0,capWithRoster=0,rosters=0,unresolved=0,maxedges=0,maxincident=0;const bounds={};
 function check(C,base){
  caps++;const G=graphs.filter(g=>g.reduce((s,m,i)=>s+pc(m&C[i]),0)===3);if(G.length<5)return;const before=rosters;
  function choose(start,depth,occupied){
   if(depth===5){
    rosters++;assert(occupied.every((m,i)=>(m&C[i])===C[i]),'complete cap coverage');
    const used=new Set(Hfull.concat(occupied.flatMap((m,i)=>lift(m,i).map(norm))));
    const S=base.map(norm);assert(new Set(S).size===19&&used.size===73,'physical roster');
    const endpoints=new Set();let edges=0;
    for(let i=0;i<S.length;i++)for(let j=0;j<i;j++){const [x,y]=pair[S[i]][S[j]];if(!used.has(x)&&!used.has(y)){edges++;endpoints.add(x);endpoints.add(y);}}
    maxedges=Math.max(maxedges,edges);maxincident=Math.max(maxincident,endpoints.size);
    const m=Math.min(edges,Math.floor(endpoints.size/2));bounds[m]=(bounds[m]||0)+1;
    if(edges>=24&&endpoints.size>=48)unresolved++;
    return;
   }
   for(let j=start;j<G.length;j++){if(G.length-j<5-depth)break;const g=G[j];if(g.some((m,i)=>m&occupied[i]))continue;choose(j+1,depth+1,occupied.map((m,i)=>m|g[i]));}
  }
  choose(0,0,[0,0,0,0]);if(rosters>before)capWithRoster++;
 }
 for(let sa=4;sa<=5;sa++)for(let sb=4;sb<=sa;sb++)for(const a of rep[sa])for(const b of rep[sb]){
  pairs++;const B=H.concat(lift(a,0),lift(b,1)),fc=forbidden(B,2),fd=forbidden(B,3);
  for(let sc=0;sc<=sb;sc++){const sd=15-sa-sb-sc;if(sd<0||sd>sb)continue;
   for(const c of by[sc])if(!(c&fc)){const X=B.concat(lift(c,2)),f=forbidden(X,3);
    for(const d of by[sd])if(!(d&fd)){tests++;if(!(d&f))check([a,b,c,d],X.concat(lift(d,3)));}
   }
  }
 }
 assert(pairs===1876&&tests===84388984&&caps===160080&&capWithRoster===2802&&rosters===6264&&unresolved===0,'full census');
 return {pairs,tests,caps,capWithRoster,rosters,unresolved,maxedges,maxincident,bounds};
}
console.log(JSON.stringify(replay(),null,2));
