export function propagateClassCosets(g,base,fixed,maxRounds=32){
 const {N,F,add,sub,opp,rep}=g,V=N*F,J=new Uint32Array(g.K),label=new Uint8Array(g.st),D=new Int16Array(g.D),history=[];
 const where=x=>{let p=x;while(J[p]!==p)p=J[p];while(J[x]!==x){let y=J[x];J[x]=p;x=y;}return p;};
 const spaces=[];
 for(const row of fixed){const H=[0,...row.space,...row.space.map(d=>opp[d])],classOf=new Int16Array(N).fill(-1),cosets=[];
  for(const [a,t]of row.cells){if(D[a]>=0&&D[a]!==t)throw Error('bad fixed row');D[a]=D[opp[a]]=t;}
  for(let p=0;p<N;p++)if(classOf[p]<0){const slice=H.map(v=>add(v,p));for(const y of slice)classOf[y]=cosets.length;cosets.push(slice);}
  if(cosets.length!==81)throw Error('wrong host cardinality');spaces.push({H,classOf,cosets});
 }
 const axes=[];for(let d=1;d<N;d++)if(D[d]>=0)axes.push(d);
 for(let i=0;i<V;i++)if(base[i]&&((i/N|0)!==2)){
   const a=J[i];if(label[a]&&label[a]!==base[i])throw Error('inconsistent bare physical ledger');
   label[a]=base[i];
 }
 let joins=0,exteriors=0,forced=0;
 function mark(f,x,n,why,evidence){const a=where(f*N+x);if(label[a]&&label[a]!==n)throw {mathematical:true,mode:why,f,x,prior:label[a],requested:n,class_id:a,evidence};if(!label[a]){label[a]=n;if(n===2)exteriors++;else forced++;}}
 function merge(f,x,y,pivot,d){let a=where(f*N+x),b=where(f*N+y);if(a===b)return;if(label[a]&&label[b]&&label[a]!==label[b])throw {mathematical:true,mode:'opposite labels under line through mandatory point',f,pivot,d,x,y,class_x:a,class_y:b,incidence_x:label[a],incidence_y:label[b]};if(b<a)[a,b]=[b,a];J[b]=a;label[a]|=label[b];joins++;}
 try {
  for(let pass=0;pass<maxRounds;pass++){const last=[joins,0,exteriors,forced],counts=[0,0];
   for(let f=0;f<F;f++){if(f===2)continue;const off=f*N,inside=[];
    for(let p=0;p<N;p++)if(label[where(off+p)]===1)inside.push(p);
    if(inside.length>27)throw {mathematical:true,mode:'28 positives',f,points:inside};
    for(const x of inside)for(const d of axes){const y=add(x,d),z=sub(D[d],add(x,y));if(y<z)merge(f,y,z,x,d);}
    for(let i=1;i<inside.length;i++)for(let j=0;j<i;j++){
      const x=inside[i],y=inside[j],d=sub(x,y),t=D[d];if(t<0)continue;
      const z=sub(t,add(x,y));mark(f,z,1,'exterior signed third',[x,y,t]);
    }
    for(let hi=0;hi<spaces.length;hi++){const {classOf,cosets}=spaces[hi],buckets=new Map;
      for(const p of inside){const v=classOf[p];if(!buckets.has(v))buckets.set(v,[]);buckets.get(v).push(p);}
      for(const [v,pts]of buckets)if(pts.length>=2){
        const [x,y]=pts,t=D[sub(x,y)],z=sub(t,add(x,y));if(t<0)throw Error('missing local line');
        if(pts.some(p=>p!==x&&p!==y&&p!==z))throw {mathematical:true,mode:'incompatible vector-coset intersection',f,host:hi,pts,x,y,z,t};
        for(const p of cosets[v])if(p!==x&&p!==y&&p!==z)mark(f,p,2,'fourth interior point in vector coset',[hi,x,y,z]);
      }
    }
    if(inside.length===27){const L=new Set(inside);for(let p=0;p<N;p++)if(!L.has(p))mark(f,p,2,'full plane exterior',inside);}
   }
   for(let i=0;i<V;i++){const x=label[where(i)];if(x&&((i/N|0)!==2))counts[x-1]++;}
   const stats={round:pass+1,unions:joins-last[0],new_exterior_classes:exteriors-last[2],new_positive_classes:forced-last[3],positive_points:counts[0],exterior_points:counts[1]};history.push(stats);
   if(!stats.unions&&!stats.new_exterior_classes&&!stats.new_positive_classes){
     const phys=new Uint8Array(V);for(let i=0;i<V;i++)if((i/N|0)!==2)phys[i]=label[where(i)];
     return {stable:true,history,physical:phys};
   }
  }
 }catch(e){if(!e.mathematical)throw e;return {stable:false,conflict:e,completed_history:history,current:[joins,exteriors,forced]};}
 return {stable:false,history};
}
