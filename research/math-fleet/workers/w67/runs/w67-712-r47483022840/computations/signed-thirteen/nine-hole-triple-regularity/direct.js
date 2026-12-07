function directReplay170(system) {
 const n=12,oldRows=system.R,oldH=system.H,pc=new Uint8Array(4096);for(let m=1;m<4096;m++)pc[m]=(m&1)+pc[m>>1];
 const trip=[],hDegree=Array(12).fill(0);for(const m of oldH)for(let i=0;i<12;i++)hDegree[i]+=m>>i&1;
 for(let a=0;a<n;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++){const t=1<<a|1<<b|1<<c;if(oldH.includes(t))continue;
 if((oldRows[a]&(t^(1<<a)))===(t^(1<<a))||(oldRows[b]&(t^(1<<b)))===(t^(1<<b))||(oldRows[c]&(t^(1<<c)))===(t^(1<<c)))continue;trip.push([a,b,c]);}
 if(trip.length!==130)throw Error("old count");const r=oldRows.map((_,v)=>trip.filter(t=>t.includes(v)).length-hDegree[v]);
 const T=Array.from({length:4096},()=>[]),sum=new Uint8Array(4096);for(let I=1;I<4096;I++){const bit=I&-I;sum[I]=sum[I^bit]+pc[oldRows[31-Math.clz32(bit)]];}
 let io=0,qual=0,repairs=0,accepted=0;
 for(let O=0;O<4096;O++){const d=pc[O];if(d>7)continue;const left=4095^O,go=d*(d-1)/2;
 for(let I=left;;I=(I-1)&left){io++;
 if(go+sum[I]===23){qual++;
 const raw=Array(n).fill(0),links=new Uint16Array(n);
 for(let x=0;x<n;x++)for(let y=0;y<x;y++){
 const pair=1<<x|1<<y;if((O&pair)===pair||((I>>x&1)&&(oldRows[x]>>y&1))||((I>>y&1)&&(oldRows[y]>>x&1)))continue;
 links[x]|=1<<y;links[y]|=1<<x;raw[x]++;raw[y]++;
 }
 const target=raw.map((v,x)=>r[x]+v);
 if(target.every(s=>s>=37&&s<=45)){
 // Find all unordered distinct marked edges satisfying the degree constraints.
 const edge=[];for(let x=0;x<n;x++)for(let y=0;y<x;y++)if((links[x]>>y&1)&&target[x]>=39&&target[y]>=39)edge.push([x,y]);
 for(let e=0;e<edge.length;e++)for(let f=e+1;f<edge.length;f++)for(let g=f+1;g<edge.length;g++){
 const trio=[edge[e],edge[f],edge[g]],deg=Array(n).fill(0);for(const [a,b] of trio){deg[a]++;deg[b]++;}
 if(deg.some((v,i)=>{const slack=target[i]-2*v-37;return slack<0||slack>2||hDegree[i]+v>Math.min(4+2*slack,5+slack)}))continue;
 repairs++;for(const [a,b]of trio){links[a]^=1<<b;links[b]^=1<<a;}
 if(!trip.some(([u,v,w])=>(links[u]>>v&1)&&(links[v]>>w&1)&&(links[w]>>u&1)))accepted++;
 for(const [a,b]of trio){links[a]^=1<<b;links[b]^=1<<a;}
 }
 }
 }if(!I)break;
 }}
 return {io,qual,repairs,accepted}; 
}
module.exports={directReplay170};
