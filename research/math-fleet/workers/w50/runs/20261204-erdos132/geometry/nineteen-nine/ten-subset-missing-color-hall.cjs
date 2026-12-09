'use strict';
/* Any ten pins realize at least eight of the nine ambient ranks. For a set
   T of potentially unforced ranks, at least |T|-1 different pairs must realize
   a member of T, even when the union of possible ranks still contains nine. */
function tenMissingHall(n=12){const pairs=[],omit=[],bits=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){pairs.push((1<<a)|(1<<b));}for(let m=0;m<1<<n;m++){let k=0;for(let q=m;q;q&=q-1)k++;if(k===10)omit.push(((1<<n)-1)^m);}
 for(let i=0;i<9;i++)bits.push(1<<i);return dom=>{const may=Array.from({length:9},()=>[]),fixed=Array.from({length:9},()=>[]);for(let e=0;e<dom.length;e++){const m=dom[e];for(let q=m;q;q&=q-1)may[31-Math.clz32(q&-q)].push(e);if(!(m&(m-1)))fixed[31-Math.clz32(m)].push(e);}
 let changed=false;for(const outside of omit){const small=[];for(let j=0;j<9;j++){if(may[j].length>pairs.length-45+3||fixed[j].some(e=>!(pairs[e]&outside)))continue;const a=[];for(const e of may[j])if(!(pairs[e]&outside)){a.push(e);if(a.length>3)break;}if(a.length<=3)small.push([bits[j],a]);}
 function visit(first,h,colors,edges){for(let i=first;i<small.length;i++){const [t,a]=small[i],b=edges.slice();for(const e of a)if(!b.includes(e))b.push(e);if(b.length>3)continue;const H=h+1,P=t|colors,need=H-1;if(b.length<need)return false;if(need>0&&b.length===need)for(const e of b){const v=dom[e]&P;if(!v)return false;if(v!==dom[e]){dom[e]=v;changed=true;}}if(H<4&&!visit(i+1,H,P,b))return false;}return true;}
 if(small.length>=2&&!visit(0,0,0,[]))return {ok:false,rule:'one-missing-color-Hall'};}return {ok:true,changed};};}
module.exports={tenMissingHall};
