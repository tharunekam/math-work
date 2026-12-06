import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {coordinates,originalSigns} from '../../conditional-39/native-host-check/marked-635162/project-eight-bare-exteriors.mjs';

export function verify1446(A,original,cert){
 const D=new Map(original);
 function grant(d,t){for(const e of new Set([d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])){if(D.has(e)&&D.get(e)!==t)throw Error('Inconsistent signed orbit');D.set(e,t);}}
 function append(seen,v){const [a,b,d,t,z]=v;if(!seen.has(a)||!seen.has(b)||a===b||A.axis(a,b)!==d||D.get(d)!==t||A.minus(t,A.plus(a,b))!==z||seen.has(z))throw Error('Invalid known join');seen.add(z);}
 function isNoncollinear(seed){for(let i=0;i<3;i++){const x=seed[i],y=seed[(i+1)%3],z=seed[(i+2)%3],d=A.axis(x,y),t=D.get(d);if(t!==undefined&&A.minus(t,A.plus(x,y))!==z)return true;}return false;}
 function same(a,b){return a.size===b.size&&[...a].every(x=>b.has(x));}
 if(cert.hypothesis.join()!=='1446,0'||D.size!==109)throw Error('Wrong input');grant(1446,0);
 const fragments=new Map();for(const [key,f]of Object.entries(cert.fragments)){if(!isNoncollinear(f.seed))throw Error('Bad fragment seed');const s=new Set(f.seed);f.joins.forEach(q=>append(s,q));if(!same(s,new Set(f.points)))throw Error('Bad fragment hull');fragments.set(Number(key),s);}
 function translated(k,t){if(!fragments.has(k))throw Error('Unknown fragment');return new Set([...fragments.get(k)].map(x=>A.plus(x,t)));}
 const [s,g]=cert.placed_plane_fragments.map(([k,t])=>translated(k,t)),common=new Set([...s].filter(x=>g.has(x)));if(!same(common,new Set(cert.shared_three))||common.size!==3)throw Error('Wrong hypothesized intersection');const union=new Set([...s,...g]);
 for(const q of cert.union_steps){if(q.join){append(union,q.join);continue;}const sh=translated(q.fragment,q.shift);if(new Set(q.shared).size<4||!q.shared.every(x=>union.has(x)&&sh.has(x)))throw Error('Plane gluing lacks four distinct points');for(const x of sh)union.add(x);}
 if(union.size<28)throw Error('The two planes could still coincide');const [a,b,c]=cert.shared_three,t=A.plus(a,A.plus(b,c));if(A.axis(a,b)!==cert.forced_orbit.direction||t!==cert.forced_orbit.total)throw Error('Incorrect forced signed line');grant(A.axis(a,b),t);
 const last=new Set(cert.final.seed);if(!isNoncollinear(cert.final.seed))throw Error('Collinear final triple');cert.final.joins.forEach(q=>append(last,q));if(last.size!==28||!same(last,new Set(cert.final.points)))throw Error('No final contradiction');
 return {fragments:[...fragments.values()].map(f=>f.size).sort(),shared:cert.shared_three,equality_union:union.size,forced:[A.axis(a,b),t],final_closure:last.size};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [proof]=process.argv.slice(2);if(!proof)throw Error('Expected physical proof file');
 const cat=JSON.parse(readFileSync(new URL('../../conditional-39/signed-input-39.json',import.meta.url))).catalogue,A=coordinates();
 console.log(JSON.stringify(verify1446(A,originalSigns(cat,A),JSON.parse(readFileSync(proof)))));
}
