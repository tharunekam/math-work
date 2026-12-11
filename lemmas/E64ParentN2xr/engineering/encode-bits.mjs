// Deterministic offline certificate encoder used to obtain the checked flat-pair manifest.
export function lzBits(s,min=76){let out=[],dict=new Map(),i=0,start=0;const K=24;function add(j){if(j+K>s.length)return;let k=s.slice(j,j+K),a=dict.get(k);if(!a){a=[];dict.set(k,a)}a.push(j);if(a.length>50)a.shift()}
while(i<s.length){let best=0,pos=0;let cand=dict.get(s.slice(i,i+K))??[];for(let z=cand.length-1;z>=0;z--){let j=cand[z],m=Math.min(i-j,s.length-i);if(m<=best)continue;let l=K;while(l<m&&s[j+l]===s[i+l])l++;if(l>best){best=l;pos=j}}
if(best>=min){if(start<i){let bin=s.slice(start,i);out.push({kind:"lit",hex:BigInt("0b"+bin).toString(16),len:i-start})}out.push({kind:"ref",distance:i-pos,len:best});for(let j=i;j<i+best;j++)add(j);i+=best;start=i;}else{add(i);i++}}
if(start<i){let bin=s.slice(start,i);out.push({kind:"lit",hex:BigInt("0b"+bin).toString(16),len:i-start})}return out}
