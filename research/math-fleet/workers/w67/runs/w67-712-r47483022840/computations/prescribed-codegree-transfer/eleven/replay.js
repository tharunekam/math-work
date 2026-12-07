"use strict";
function verify(input) {
 const target=[99,100,101,102,102,102,102,102,101,99],previous=[72,73,74,75,75,75,75,74,72];
 const n=11,tris=[],pairs=[],quads=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){pairs.push((1<<a)|(1<<b));for(let c=b+1;c<n;c++){tris.push((1<<a)|(1<<b)|(1<<c));for(let d=c+1;d<n;d++)quads.push((1<<a)|(1<<b)|(1<<c)|(1<<d));}}
 function assert(ok,message){if(!ok)throw Error(message);}
 const tripleId=new Map(tris.map((m,i)=>[m,i])),pairFaces=pairs.map(p=>tris.map((t,i)=>(t&p)===p?i:-1).filter(i=>i>=0));
 const quadFaces=quads.map(q=>tris.map((t,i)=>(t&q)===t?i:-1).filter(i=>i>=0));
 function scan(bits,e){assert(bits.length===165&&/^[01]+$/.test(bits),"wrong incidence width");assert(bits.split("1").length-1===e,"wrong ordinary edge count");
   for(const q of quadFaces)assert(!q.every(i=>bits[i]==="1"),"ordinary tetrahedron");
   return pairFaces.map(face=>face.reduce((s,i)=>s+(bits[i]==="1"),0));}
 let positive={};for(const [e,rows] of [[101,input.E101],[102,input.E102]]){assert(rows.length===(e===101?2732:40),"ordinary roster length");assert(new Set(rows).size===rows.length,"duplicated labelled word");const histogram=Array(10).fill(0);for(const w of rows)for(const c of scan(w,e))histogram[c]++;positive[e]={types:rows.length,quadruples:330*rows.length,pairs:55*rows.length,codegreeHistogram:histogram};}
 const witnesses=[];for(let c=0;c<=9;c++){const w=input.witnesses[c],marks=Array(165).fill("0");assert(new Set(w).size===w.length,"repeated witness face");for(const t of w){const j=tripleId.get(t);assert(j!==undefined,"invalid witness triple");marks[j]="1";}const degrees=scan(marks.join(""),target[c]);assert(degrees[0]===c,"wrong distinguished codegree");witnesses.push({codegree:c,edges:w.length,quadruples:330});}
 const upper=[];for(let c=0;c<=9;c++){const numerator=2*75+c*(previous[c-1]||0)+(9-c)*(previous[c]||0);upper.push({codegree:c,numerator,denominator:8,bound:Math.min(102,Math.floor(numerator/8))});assert(upper[c].bound===target[c],"nonmatching deletion bound");}
 return {completePositiveRosters:positive,upper,witnesses,maxima:target};
}
if(typeof module!=="undefined"&&require.main===module){const fs=require("node:fs");const [p,q,r]=process.argv.slice(2);const rows=f=>fs.readFileSync(f,"utf8").trim().split(/\r?\n/);console.log(JSON.stringify(verify({E101:rows(p),E102:rows(q),witnesses:JSON.parse(fs.readFileSync(r,"utf8"))}),null,2));}
