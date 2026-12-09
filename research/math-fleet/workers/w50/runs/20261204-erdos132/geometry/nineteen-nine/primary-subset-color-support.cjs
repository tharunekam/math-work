'use strict';
const {coverAtMost}=require('./diameter-blocks.cjs');
const pop=new Uint8Array(512);for(let i=1;i<512;i++)pop[i]=1+pop[i&(i-1)];
function subsetSupport(n,edges){const id=Array.from({length:n},()=>[]);let c=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)id[i][j]=id[j][i]=c++;const bad=new Uint8Array(1<<n);
 for(let m=0;m<1<<n;m++){let v=m,k=0;for(;v;v&=v-1)k++;if(k!==10)continue;const es=edges.filter(([a,b])=>(m>>a&1)&&(m>>b&1));if(es.length&&(!coverAtMost(es,3)||coverAtMost(es,2)))bad[m]=1;}
 return d=>{let changed=false,why='';
 function constrain(mask,u){let fixed=0;const E=[];for(let x=mask;x;x&=x-1){const a=31-Math.clz32(x&-x);for(let y=x&(x-1);y;y&=y-1){const b=31-Math.clz32(y&-y),e=id[a][b];E.push(e);if(!(d[e]&(d[e]-1)))fixed|=d[e];}}const need=u&~fixed;
  for(let q=need;q;q=(q-1)&need){const k=pop[q];if(k>3)continue;const supporters=[];for(const e of E)if(d[e]&q){supporters.push(e);if(supporters.length>k)break;}
   if(supporters.length<k){why='subset-color-Hall';return false;}if(supporters.length===k)for(const e of supporters){const v=d[e]&q;if(v!==d[e]){d[e]=v;changed=true;}}}return true;}
 function rule(size,min,filter){if(size>n)return true;function visit(next,mask,h,u){const req=size-h;for(let x=next;x<=n-req;x++){let z=u;for(let t=mask;t;t&=t-1){z|=d[id[x][31-Math.clz32(t&-t)]];if(pop[z]>min)break;}if(pop[z]>min)continue;const M=mask|(1<<x);if(req>1){if(!visit(x+1,M,h+1,z))return false;}else if(!filter||bad[M]){if(pop[z]<min){why='subset-mandatory-'+size;return false;}if(!constrain(M,z))return false;}}return true;}return visit(0,0,0,0);}
 if(!rule(10,8,true)||!rule(11,8,false)||!rule(8,7,false))return {ok:false,rule:why};return {ok:true,changed};};}
module.exports={subsetSupport};