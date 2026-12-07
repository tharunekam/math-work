// Complete hereditary four-colour extensions from the 111 planar six-site representatives.
// Each candidate is checked against the entire orbit of every six-subset containing
// the new vertex. The parent certifies every other six-subset.
import fs from 'node:fs';
import { createHash } from 'node:crypto';

function toolsSix(roots){
 function perms(n){const a=Array.from({length:n},(_,i)=>i),out=[];function rec(i){if(i===n){out.push([...a]);return;}for(let j=i;j<n;j++){[a[i],a[j]]=[a[j],a[i]];rec(i+1);[a[i],a[j]]=[a[j],a[i]];}}rec(0);return out}
 function key(g,ord,n){let map=0x8888,next=0,num=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const c=g[ord[i]*10+ord[j]],v=(map>>>(c*4))&15;let d=v;if(v===8){d=next++;map=(map&~(15<<(4*c)))|(d<<(4*c));}num=num*4+d;}return num;}
 function keyStr(g,ord,n){let map=0x8888,next=0,s='';for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const c=g[ord[i]*10+ord[j]],v=(map>>>(c*4))&15;let d=v;if(v===8){d=next++;map=(map&~(15<<(4*c)))|(d<<(4*c));}s+=String(d);}return s;}
 function mat(word,n){let g=new Uint8Array(100),i0=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)g[10*i+j]=g[10*j+i]=+word[i0++];return g;}
 function combos(n,k){const r=[],a=[];function rec(lo){if(a.length==k){r.push(a.slice());return;}for(let i=lo;i<n;i++){a.push(i);rec(i+1);a.pop();}}rec(0);return r;}
 const p6=perms(6),allowed=new Set();for(const w of roots){const g=mat(w,6);for(const p of p6)allowed.add(key(g,p,6));}
 function grow(parents,n) {
   const ps=perms(n+1),lookup=new Set(),out=[],perParent=[],ident=Array.from({length:n+1},(_,i)=>i),subs=combos(n,5);
   const str=n>=7;let keptRows=0;
   for(let root of parents){let g=mat(root,n),keptHere=0;
     const screens=subs.map(s=>{let bits=new Uint8Array(1024),o=[...s,n];for(let k=0;k<1024;k++){for(let j=0;j<5;j++)g[s[j]*10+n]=g[n*10+s[j]]=(k>>2*j)&3;bits[k]=allowed.has(key(g,o,6))?1:0;}return bits;});
     for(let m=0;m<4**n;m++){let ok=true;for(let t=0;t<subs.length;t++){let z=0;for(let j=0;j<5;j++)z|=((m>>2*subs[t][j])&3)<<(2*j);if(!screens[t][z]){ok=false;break;}}if(!ok)continue;
       for(let j=0;j<n;j++)g[10*j+n]=g[10*n+j]=(m>>2*j)&3;
       keptHere++;keptRows++;
       const v=str?keyStr(g,ident,n+1):key(g,ident,n+1);if(lookup.has(v))continue;
       let min=null;
       for(const p of ps){const x=str?keyStr(g,p,n+1):key(g,p,n+1);lookup.add(x);if(min===null||x<min)min=x;}
       out.push(str?min:min.toString(4).padStart(n*(n+1)/2,'0'));
     }perParent.push([root,keptHere]);}
   return {n:n+1,parents:parents.length,classes:out.sort(),surviving_rooted_rows:keptRows,labelled_orbit_size:lookup.size,perParent};
 }
 function verify(parents,n,targets,iso){
   const ident=Array.from({length:n+1},(_,i)=>i),sets=combos(n,5),perParent=[],kept=[],missing=[];
   for(let [rootName,root] of parents){let g=mat(root,n),grid=[];
     for(let subset of sets){let ok=new Uint8Array(1024),order=[...subset,n];for(let k=0;k<1024;k++){for(let j=0;j<5;j++)g[subset[j]*10+n]=g[n*10+subset[j]]=(k>>2*j)&3;ok[k]=allowed.has(key(g,order,6))?1:0;}grid.push(ok);}
     let count=0;
     for(let m=0;m<4**n;m++){let ok=true;for(let t=0;t<sets.length;t++){const S=sets[t];let z=((m>>2*S[0])&3)|(((m>>2*S[1])&3)<<2)|(((m>>2*S[2])&3)<<4)|(((m>>2*S[3])&3)<<6)|(((m>>2*S[4])&3)<<8);if(!grid[t][z]){ok=false;break;}}if(!ok)continue;
         for(let j=0;j<n;j++)g[10*j+n]=g[10*n+j]=(m>>2*j)&3;
         let w=keyStr(g,ident,n+1); count++;let reach=[];
         for(const [id,model] of targets){let I=iso(w,model,n+1);if(I)reach.push([id,I]);}
         if(reach.length===0)missing.push([rootName,m,w]);else if(reach.length===1)kept.push([rootName,m,w,...reach[0]]);else throw Error('duplicate model');
     }
     perParent.push([rootName,count]);
   }
   return {from:n,to:n+1,total:parents.length*(4**n),roots:parents.length,kept,missing,perParent};
 }
 return {grow, verify, allowed: allowed.size};
}

function sameGraph(left,right,n){
 const make=w=>{let a=Array.from({length:n},()=>Array(n).fill(-1)),j=0;for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)a[x][y]=a[y][x]=+w[j++];return a;};
 const A=make(left),B=make(right),colors=[0,1,2,3],orderP=[];
 function pperm(p,used){if(p.length===4){orderP.push(p);return;}for(let c of colors)if(!used.includes(c))pperm([...p,c],[...used,c]);}pperm([],[]);
 for(let u of orderP){const sig=(x,fn)=>{let a=[0,0,0,0];for(let c of x)if(c>=0)a[fn(c)]++;return a.join('');};const a=A.map(x=>sig(x,c=>u[c])),b=B.map(x=>sig(x,c=>c));
  const dom=a.map(x=>b.map((y,j)=>x===y?j:-1).filter(j=>j>=0));if(dom.some(d=>!d.length))continue;
  const order=Array.from({length:n},(_,i)=>i).sort((i,j)=>dom[i].length-dom[j].length),v=[];
  function step(t,used){if(t===n)return true;let i=order[t];for(let j of dom[i]){if(used>>j&1)continue;let ok=true;for(let s=0;s<t;s++){const k=order[s];if(u[A[i][k]]!==B[j][v[k]]){ok=false;break;}}if(!ok)continue;v[i]=j;if(step(t+1,used|1<<j))return true;}return false;}
  if(step(0,0))return {vertices:v.slice(),colours:u.slice()};
 }return null;
}

function main(path, receipt) {
  const data = fs.readFileSync(path);
  const inputSHA = createHash('sha256').update(data).digest('hex');
  if (inputSHA !== '896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e') {
    throw new Error('unexpected input catalogue');
  }
  const rows = data.toString().trim().split(/\r?\n/).map(line => line.split(/\s+/));
  const classes = (n, keptOnly) => rows
    .filter(([,kind,size]) => Number(size) === n && (!keptOnly || kind === 'K'))
    .map(([id,kind,,word]) => ({id:Number(id),kind,word}));
  const expected = (n) => classes(n, true).map(({id,word}) => [id,word]);
  const roots = classes(6,true).map(r => r.word);
  if (roots.length !== 111) throw new Error('incorrect initial root count');
  const solver = toolsSix(roots);
  const seven = solver.grow(roots, 6);
  const eight = solver.grow(seven.classes, 7);
  const matches = {};
  for (const stage of [seven,eight]) {
    matches[stage.n] = stage.classes.map(word => {
      const witnesses = [];
      for (const model of classes(stage.n,false)) {
        const relabel = sameGraph(word,model.word,stage.n);
        if (relabel) witnesses.push({id:model.id,kind:model.kind,model:model.word,...relabel});
      }
      if (witnesses.length !== 1) throw new Error('unmatched or duplicate profile');
      return {normalized:word,...witnesses[0]};
    });
  }
  const onlyRejected = matches[7].filter(w => w.kind === 'F');
  if (onlyRejected.length !== 1 || onlyRejected[0].id !== 5470) throw new Error('seven-site catalogue mismatch');
  const extensionsRejected = eight.perParent.find(([word]) => word === onlyRejected[0].normalized)[1];
  if (extensionsRejected !== 0) throw new Error('the exceptional seven-site model extended');
  const nine = solver.verify(expected(8),8,expected(9),sameGraph);
  const ten = solver.verify(expected(9),9,[],sameGraph);
  if (seven.classes.length !== 37 || eight.classes.length !== 14 || nine.missing.length ||
      nine.kept.length !== 14 || ten.missing.length || ten.kept.length) {
    throw new Error('unexpected hereditary endpoint');
  }
  const result = {sourceSHA256:inputSHA,normalizedSixOrbitSize:solver.allowed,
    seven,eight,matches,nine,ten,exceptionalSevenExtensions:extensionsRejected};
  fs.writeFileSync(receipt,JSON.stringify(result,null,2)+'\n');
  console.log('tested',111*4**6,37*4**7,nine.total,ten.total);
  console.log('surviving rooted rows',seven.surviving_rooted_rows,eight.surviving_rooted_rows,nine.kept.length,0);
  console.log('labelled classes modulo vertex and colour relabelling',37,14,4,0);
}
main(process.argv[2],process.argv[3]);
