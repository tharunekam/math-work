import { readFileSync } from "node:fs";

function sharpWitnesses(){const base=[64,97,50,95],out=[];for(const [q,start] of [[314090,11],[235594,12]]){const D=7*q;for(const flip of [false,true]){let r=Array.from({length:44},(_,i)=>Number(i===start||flip&&i===43)),z=new Uint8Array(r),next=new Uint8Array(44);for(let t=0;t<D;t++){let a=(base[t%4]>>(t%7))&1,b=(base[t%4]>>((t+1)%7))&1;for(let i=0;i<44;i++)next[i]=z[i]^Number(Boolean((i===0?a:z[i-1])||(i===0?b:i===1?a:z[i-2])));[z,next]=[next,z];}let hits=[];for(let j=0;j<44;j++){if((D+j)%2&&z[0]===0)hits.push(j);for(let k=0;k<43-j;k++)next[k]=z[k+1]^Number(Boolean(z[k]||(k===0?(D+j)%2:z[k-1])));[z,next]=[next,z];}if(flip?hits.length!==0:hits.length!==1||hits[0]!==43)throw Error("Invalid physical obstruction");out.push({q,perturbation:start,extra_at_endpoint:flip,all_witnesses_through_D_plus_43:hits.map(i=>D+i),physical_scalar_front_updates:44*D});}}return out}

const text=JSON.stringify(sharpWitnesses(),null,2)+"\n";
if(process.argv[2]){if(readFileSync(process.argv[2],"utf8").replaceAll("\r\n","\n")!==text)throw Error("Physical sharp witnesses differ");}
else process.stdout.write(text);
