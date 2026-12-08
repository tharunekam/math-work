'use strict';
const fs=require('fs'),{run}=require('./mixed-axis-phase-pairs.js'),{bank,distinctSites}=require('./distinct-mixed-phase-pairs.js');
const [kind,dir,lo,hi,dest]=process.argv.slice(2);const out=run(dir,Number(lo),Number(hi),{first:'.',bank:bank(kind),sites:(A,w)=>distinctSites(A,kind,w)});fs.writeFileSync(dest,JSON.stringify(out));
