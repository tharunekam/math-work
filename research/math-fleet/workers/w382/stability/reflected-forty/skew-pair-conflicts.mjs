function makePairSearch(n=45,target=38){
 const split=23, L=(1<<Math.min(n,split))-1,H=n>split?(1<<(n-split))-1:0,N=2*n;
 const slot=new Uint8Array(N),bit=new Int32Array(N),op=new Uint8Array(N);
 const aps=Array.from({length:N*N},()=>[]),degree=new Int16Array(n);
 for(let i=0;i<N;i++){const j=i%n;slot[i]=(i>=n?2:0)+(j>=split?1:0);bit[i]=1<<(j%split);op[i]=i<n?i+n:i-n;}
 for(let d=1;3*d<N;d++)for(let x=0;x+3*d<N;x++){
  const row=[x,x+d,x+2*d,x+3*d].map(v=>v<n?v:3*n-1-v);
  if(row.some(v=>row.includes(op[v])))continue;
  for(const v of row)degree[v%n]++;
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
   const rest=row.filter((_,k)=>k!==i&&k!==j);
   aps[row[i]*N+row[j]].push(...rest);aps[row[j]*N+row[i]].push(...rest);
  }
 }
 const pc=v=>{v-=v>>>1&0x55555555;v=(v&0x33333333)+(v>>>2&0x33333333);return ((v+(v>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};
 return function solve(prefix=[]){
  const edge=new Int32Array(N*4),selected=[],touch=[],removed=[],usable=new Int32Array([L,H,L,H]);
  let found=null,nodes=0;
  function choose(v){
   const save=touch.length;
   const b=bit[v],s=slot[v],q=4*v;
   const old=Array.from(usable);
   usable[s]&=~b;usable[s^2]&=~b;
   for(let g=0;g<4;g++)usable[g]&=~edge[q+g];
   for(const u of selected){
    const moves=aps[v*N+u];
    for(let k=0;k<moves.length;k+=2){
     const a=moves[k],c=moves[k+1];
     if(!(usable[slot[a]]&bit[a])||!(usable[slot[c]]&bit[c]))continue;
     const ac=a*4+slot[c],ca=c*4+slot[a];
     if(!(edge[ac]&bit[c])){
      edge[ac]|=bit[c];edge[ca]|=bit[a];touch.push(ac,ca);removed.push(bit[c],bit[a]);
     }
    }
   }
   selected.push(v);return [save,old];
  }
  function undo(state){selected.pop();while(touch.length>state[0])edge[touch.pop()]^=removed.pop();usable.set(state[1]);}
  function go(){
   nodes++;const need=target-selected.length;
   if(need<=0){found=selected.map(v=>v<n?v+1:3*n-v).sort((a,b)=>a-b);return true;}
   const lo=usable[0]|usable[2],hi=usable[1]|usable[3];
   const slack=pc(lo)+pc(hi)-need;if(slack<0)return false;
   let matched=0,best=-1,high=-1;
   const match=[usable[0]&~usable[2],usable[1]&~usable[3],usable[2]&~usable[0],usable[3]&~usable[1]];
   for(let side=0;side<2;side++)for(let vars=side?hi:lo;vars;vars&=vars-1){
    const b=vars&-vars,i=side*split+31-Math.clz32(b),p=i*4,m=(i+n)*4;
    const f=!!(usable[side]&b),s=!!(usable[side+2]&b);
    let degP=0,degM=0;
    for(let g=0;g<4;g++){if(f)degP+=pc(edge[p+g]&usable[g]);if(s)degM+=pc(edge[m+g]&usable[g]);}
    const val=(f&&s?Math.min(degP,degM)*2+Math.max(degP,degM):150+degP+degM)*100+degree[i];
    if(val>high){high=val;best=i;}
    if(f!==s){
     const q=f?p:m,sg=f?side:side+2;
     if(!(match[sg]&b))continue;
     match[sg]^=b;
     for(let g=0;g<4;g++){
      const cand=match[g]&edge[q+g];if(cand){match[g]^=cand&-cand;if(++matched>slack)return false;break;}
     }
    }
   }
   const b=bit[best],s=slot[best];
   if(usable[s]&b){const state=choose(best);const ok=go();undo(state);if(ok)return true;}
   if(selected.length&&(usable[s+2]&b)){const state=choose(best+n);const ok=go();undo(state);if(ok)return true;}
   if(slack>0){
    const a=usable[s],c=usable[s+2];usable[s]&=~b;usable[s+2]&=~b;const ok=go();
    usable[s]=a;usable[s+2]=c;if(ok)return true;
   }return false;
  }
  const used=new Set();
  for(const [p,s]of prefix){if(!Number.isInteger(p)||p<1||p>n||used.has(p)||![-1,1,2].includes(s))throw Error('invalid prefix');used.add(p);
   const i=p-1;if(s===2){usable[slot[i]]&=~bit[i];usable[slot[i]+2]&=~bit[i];}
   else {const v=s===1?i:i+n;if(!(usable[slot[v]]&bit[v]))return {prefix,nodes,found};choose(v);}
  }
  go();return {prefix,nodes,found};
 };
}
export {makePairSearch};
