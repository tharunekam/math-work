import java.io.*;
import java.nio.file.*;
import java.util.*;
import javax.xml.parsers.DocumentBuilderFactory;
import javax.xml.transform.*;
import javax.xml.transform.dom.DOMSource;
import javax.xml.transform.stream.StreamResult;
import org.w3c.dom.*;
import com.vzome.api.Application;
import com.vzome.core.algebra.*;
import com.vzome.core.commands.XmlSaveFormat;
import com.vzome.core.construction.FreePoint;
import com.vzome.core.math.symmetry.*;
import com.vzome.core.model.*;

// Reconstruct a stock edit history with one StrutCreation for each final edge.
// A single temporary radial strut initializes the first non-origin anchor.
class NativeHistory {
    static Element strut(org.w3c.dom.Document dst, Symmetry sym, AlgebraicVector a, AlgebraicVector b) {
        var off=b.minus(a);
        Axis axis=sym.getAxis(off);
        if (axis==null) throw new IllegalStateException("No native axis for "+off);
        if (axis.getDirection().getName().matches("[0-9]+")) throw new IllegalStateException("Custom direction");
        Element e=dst.createElement("StrutCreation");
        XmlSaveFormat.serializePoint(e, "anchor", new FreePoint(a));
        XmlSaveFormat.serializeAxis(e, "symm","dir","index","sense",axis);
        XmlSaveFormat.serializeNumber(e,"len",axis.getLength(off));
        return e;
    }
    static String label(AlgebraicVector v){return v.getVectorExpression(AlgebraicField.ZOMIC_FORMAT);}
    public static void main(String[] args) throws Exception {
        var app=new Application(failure->{throw new IllegalStateException(failure);});
        var in=Path.of(args[0]);com.vzome.api.Document model;
        try (var f=Files.newInputStream(in)) {model=app.loadDocument(f);}
        var sys=model.getDocumentModel().getSymmetrySystem();
        var sym=sys.getSymmetry();var field=model.getDocumentModel().getField();var origin=field.origin(3);
        var edges=new TreeMap<String,AlgebraicVector[]>();
        var vertices=new TreeMap<String,AlgebraicVector>();
        for(Manifestation m:model.getDocumentModel().getRealizedModel()){
            if(m.isHidden())continue;
            if(m instanceof Strut e){
                var a=e.getLocation();var b=a.plus(e.getOffset());
                if(label(a).compareTo(label(b))>0){var tmp=a;a=b;b=tmp;}
                edges.put(label(a)+";"+label(b),new AlgebraicVector[]{a,b});
            } else if (m instanceof Connector c) vertices.put(label(c.getLocation()),c.getLocation());
        }
        var parser=DocumentBuilderFactory.newInstance();parser.setNamespaceAware(true);
        var dst=parser.newDocumentBuilder().parse(in.toFile());
        var hist=(Element)dst.getElementsByTagName("EditHistory").item(0);while(hist.hasChildNodes())hist.removeChild(hist.getFirstChild());
        var first=vertices.values().stream().filter(v->{var a=sym.getAxis(v);return a!=null&&a.getDirection().getName().equals("blue");}).findFirst().orElseThrow();
        hist.appendChild(strut(dst,sym,origin,first));var reached=new HashSet<AlgebraicVector>();reached.add(first);
        while(!edges.isEmpty()){
            int before=edges.size();
            for(var it=edges.entrySet().iterator();it.hasNext();){
                var edge=it.next().getValue();var a=edge[0];var b=edge[1];
                if(!reached.contains(a)){if(!reached.contains(b))continue;var tmp=a;a=b;b=tmp;}
                hist.appendChild(strut(dst,sym,a,b));reached.add(b);it.remove();
            }
            if(edges.size()==before)throw new IllegalStateException("disconnected");
        }
        hist.appendChild(dst.createElement("DeselectAll"));
        var remove=dst.createElement("SelectManifestation");remove.setAttribute("startSegment",label(origin));remove.setAttribute("endSegment",label(first));hist.appendChild(remove);
        var pt=dst.createElement("SelectManifestation");pt.setAttribute("point",label(origin));hist.appendChild(pt);hist.appendChild(dst.createElement("Hide"));
        hist.setAttribute("editNumber",String.valueOf(hist.getChildNodes().getLength()));
        var transformer=TransformerFactory.newInstance().newTransformer();transformer.setOutputProperty(OutputKeys.INDENT,"yes");transformer.transform(new DOMSource(dst),new StreamResult(Path.of(args[1]).toFile()));
    }
}
