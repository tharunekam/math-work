import {affineZero} from './torsion-zero.mjs';
import {coset} from './project-coset.mjs';
import {openBox} from './open-box.mjs';
import {simpleArm} from './first-arm.mjs';
import {twoLegTerms} from './two-legs.mjs';
import {deepStrictEqual} from 'node:assert';
import {readFileSync} from 'node:fs';
export function replay(){
 const D=3**12,box=[[[1,0,0],1],[[-1,0,0],1],[[0,1,0],1],[[0,-1,0],1],[[0,0,1],1],[[0,0,-1],1],[[1,-1,0],1],[[-1,1,0],1]];
 const ordered=[[[-1,0],0],[[1,-1],0],[[0,1],1],[[1,0],1],[[-1,0],1],[[0,-1],1]],one=[],two=[];
 for(let B=1;B<4;B++)for(let C=1;C<4;C++)if(B!==C){
 for(let Q=1;Q<4;Q++){let nodes=0,families=new Map;
 for(let k=0;k<3;k++)for(let h=0;h<4;h++){let out=affineZero(simpleArm(B,C,Q,h,k),4);nodes+=out.nodes;
 for(let F of out.solutions){let cos=coset(F.slice(0,3));families.set(cos.key,cos);}}
 let mirror=0,empty=0;for(const x of families.values()){const F=x.F;
 const ok=[0,1].some(i=>(Q+[B,C][i])%4===0&&(F[i].c+F[2].c)%D===0&&F[i].v.every((v,j)=>v+F[2].v[j]===0));
 if(ok){mirror++;continue;}if(openBox(x,[B,C,Q],box))throw Error('nonmirror cone solution');empty++;}
 one.push({B,C,Q,nodes,mirror,empty});}
 for(let i of [1,2])for(let j of [0,2]){let nodes=0,raw=0;const good=new Map;
 for(let h=0;h<4;h++){const out=affineZero(twoLegTerms(B,C,i,j,h),3);nodes+=out.nodes;raw+=out.solutions.length;
 for(const f of out.solutions){const cs=coset(f.slice(0,2));if(openBox(cs,[B,C],ordered))good.set(cs.key,cs);}}
 if(good.size)throw Error('two compatible nonleaves in sorted triple');two.push({B,C,i,j,nodes,raw});}}
 return {one,two};
}
const result=replay();
deepStrictEqual(result,JSON.parse(readFileSync(new URL('triangle-free-receipt.json',import.meta.url),'utf8')));
console.log(JSON.stringify({singleAssignments:result.one.length,pairedAssignments:result.two.length,admissibleNonmirror:0,compatibleNonleafPairs:0}));
