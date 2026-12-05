import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
function fragmentAffineRanks(flags){const n=2187,F=3481,pows=[1,3,9,27,81,243,729],digits=Array.from({length:n},(_,x)=>pows.map(p=>Math.floor(x/p)%3)),hist=Array(8).fill(0);for(let f=0;f<F;f++){let first=null,basis=Array(7).fill(null);for(let x=0;x<n;x++)if(flags[f*n+x]===1){if(first===null){first=digits[x];continue;}const v=digits[x].map((y,j)=>(y-first[j]+3)%3);for(let j=0;j<7;j++)if(v[j]){if(!basis[j]){const inv=v[j];basis[j]=v.map(t=>t*inv%3);break;}const c=v[j];for(let k=j;k<7;k++)v[k]=(v[k]-c*basis[j][k]+6)%3;}}const rank=basis.filter(Boolean).length;if(rank<4)throw Error('fragment '+f+' may fit in a vector plane');hist[rank]++;}return hist;}
const directory=process.argv[2];if(!directory)throw Error('pass short-domain directory');
const flags=Buffer.concat([0,1150,2300,3450].map(i=>inflateSync(Buffer.from(JSON.parse(readFileSync(join(directory,'bare-physical-flags-'+i+'.json'))).flags_zlib_base64,'base64'))));
const raw=createHash('sha256').update(flags).digest('hex');if(raw!=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0')throw Error('changed bare labels');
console.log(JSON.stringify({labels:raw,affine_rank_histogram:fragmentAffineRanks(flags)}));
