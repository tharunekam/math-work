import com.vzome.api.Application;
import com.vzome.core.algebra.AlgebraicField;
import com.vzome.core.algebra.AlgebraicVector;
import com.vzome.core.math.symmetry.Symmetry;
import com.vzome.core.model.Connector;
import com.vzome.core.model.Strut;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;
import javax.xml.parsers.DocumentBuilderFactory;
import javax.xml.transform.TransformerFactory;
import javax.xml.transform.dom.DOMSource;
import javax.xml.transform.stream.StreamResult;
import org.w3c.dom.Document;
import org.w3c.dom.Element;

class PresetHistory {
    record Segment(AlgebraicVector a, AlgebraicVector b) {
        Segment reverse() { return new Segment(b,a); }
    }

    final Document xml;
    final Element history;
    final Symmetry symmetry;
    final AlgebraicField field;
    final Set<AlgebraicVector> targetVertices = new HashSet<>();
    final LinkedHashSet<AlgebraicVector> scaffoldVertices = new LinkedHashSet<>();
    final LinkedHashSet<Segment> scaffoldSegments = new LinkedHashSet<>();

    PresetHistory(Document xml, Symmetry symmetry) {
        this.xml = xml;
        this.history = (Element)xml.getElementsByTagName("EditHistory").item(0);
        this.symmetry = symmetry;
        this.field = symmetry.getField();
        while (history.hasChildNodes()) history.removeChild(history.getFirstChild());
    }

    Element edit(String type) {
        Element item = xml.createElement(type);
        history.appendChild(item);
        return item;
    }

    void point(AlgebraicVector point) {
        edit("SelectManifestation").setAttribute("point", NativeHistory.label(point));
    }

    void temporary(Segment target) {
        var d=target.b.minus(target.a);
        var axis=symmetry.getAxis(d);
        var raw=axis.getLength(d);
        var unit=axis.getDirection().getUnitLength();
        // The resulting number a+b*phi describes a steps of size phi^2
        // and b steps of size phi^3, each scaled by this family's fixed unit.
        var coefficients=raw.dividedBy(unit.times(field.createPower(2))).getFactors();
        var current=target.a;
        for (int i=0; i<coefficients.length; i++) {
            var coefficient=coefficients[i];
            if (coefficient.getDenominator().intValueExact()!=1) throw new IllegalStateException("noninteger step count");
            int count=coefficient.getNumerator().intValueExact();
            if (count<0) throw new IllegalStateException("negative step count");
            var step=d.scale(unit.times(field.createPower(2+i)).dividedBy(raw));
            for(int j=0;j<count;j++) {
                var next=current.plus(step);
                var segment=new Segment(current,next);
                if (!scaffoldSegments.contains(segment.reverse()) && scaffoldSegments.add(segment))
                    history.appendChild(NativeHistory.strut(xml,symmetry,current,next));
                scaffoldVertices.add(current);
                scaffoldVertices.add(next);
                current=next;
            }
        }
        if (!current.equals(target.b)) throw new IllegalStateException("wrong chain endpoint");
    }

    void write(Iterable<Segment> edges,Path output) throws Exception {
        var origin=field.origin(3);
        Comparator<AlgebraicVector> lexical=Comparator.comparing(NativeHistory::label);
        var first=targetVertices.stream().filter(v->{
            var axis=symmetry.getAxis(v);
            return axis!=null && axis.getDirection().getName().equals("blue");
        }).min(lexical).orElseThrow();
        temporary(new Segment(origin,first));
        var reached=new HashSet<AlgebraicVector>(); reached.add(first);
        while(reached.size()<targetVertices.size()) {
            int previous=reached.size();
            for (var edge:edges) {
                boolean a=reached.contains(edge.a), b=reached.contains(edge.b);
                if(a==b) continue;
                var s=a?edge:edge.reverse();
                temporary(s);
                reached.add(s.b);
            }
            if(reached.size()==previous)throw new IllegalStateException("disconnected graph");
        }
        edit("DeselectAll");
        for(var s:scaffoldSegments) {
            var select=edit("SelectManifestation");
            select.setAttribute("startSegment",NativeHistory.label(s.a));
            select.setAttribute("endSegment",NativeHistory.label(s.b));
        }
        for(var p:scaffoldVertices) if(!targetVertices.contains(p)) point(p);
        edit("Hide");
        int joins=0;
        for(var edge:edges) {
            edit("DeselectAll");
            point(edge.a);
            point(edge.b);
            edit("JoinPoints");
            joins++;
        }
        edit("DeselectAll");
        history.setAttribute("editNumber",String.valueOf(history.getChildNodes().getLength()));
        var transformer=TransformerFactory.newInstance().newTransformer();
        transformer.transform(new DOMSource(xml),new StreamResult(output.toFile()));
        System.out.printf("%d nodes, %d two-point joins, %d scaffold struts, %d internal points hidden%n",
            reached.size(),joins,scaffoldSegments.size(),scaffoldVertices.size()-targetVertices.size());
    }

    public static void main(String[] args) throws Exception {
        var input=Path.of(args[0]);
        var app=new Application(failure->{throw new IllegalStateException(failure);});
        com.vzome.api.Document original;
        try(var stream=Files.newInputStream(input)){original=app.loadDocument(stream);}
        var factory=DocumentBuilderFactory.newInstance();factory.setNamespaceAware(true);
        var history=new PresetHistory(factory.newDocumentBuilder().parse(input.toFile()),
            original.getDocumentModel().getSymmetrySystem().getSymmetry());
        var edges=new TreeMap<String,Segment>();
        for(var obj:original.getDocumentModel().getRealizedModel()) {
            if(obj.isHidden()) continue;
            if(obj instanceof Connector c)history.targetVertices.add(c.getLocation());
            else if(obj instanceof Strut s){
                var edge=new Segment(s.getLocation(),s.getEnd());
                var ordered=NativeHistory.label(edge.a).compareTo(NativeHistory.label(edge.b))>0 ? edge.reverse():edge;
                edges.put(NativeHistory.label(ordered.a)+";"+NativeHistory.label(ordered.b),edge);
            }
        }
        history.write(edges.values(),Path.of(args[1]));
    }
}
