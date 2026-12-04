import java.io.*;
import java.nio.file.*;
import com.vzome.api.Application;
import com.vzome.api.Document;
import com.vzome.core.algebra.*;
import com.vzome.core.model.*;
import com.vzome.core.math.symmetry.*;
import javax.xml.parsers.DocumentBuilderFactory;

class Replay {
    static String coordinate(AlgebraicVector vector) {
        StringBuffer result = new StringBuffer();
        vector.getVectorExpression(result, AlgebraicField.VEF_FORMAT);
        return result.toString().trim();
    }

    public static void main(String[] args) throws Exception {
        Application app = new Application(failure -> { throw new IllegalStateException(failure); });
        try (InputStream input = Files.newInputStream(Path.of(args[0]))) {
            Document doc = app.loadDocument(input);
            System.out.printf("%d balls, %d struts%n", doc.getBalls().size(), doc.getStruts().size());
            if (args.length > 3) {
                var xml = DocumentBuilderFactory.newInstance().newDocumentBuilder().parse(args[0]);
                var orbits = xml.getElementsByTagName("Direction");
                var symmetry = doc.getDocumentModel().getSymmetrySystem().getSymmetry();
                try (PrintWriter out = new PrintWriter(Files.newBufferedWriter(Path.of(args[3])))) {
                    for (int i = 0; i < orbits.getLength(); ++i) {
                        var tag = (org.w3c.dom.Element)orbits.item(i);
                        var name = tag.getAttribute("name");
                        var orbit = symmetry.getDirection(name);
                        if (orbit == null) {
                            System.err.println("No direction assigned for " + name);
                            continue;
                        }
                        for (Axis axis : orbit) {
                            out.println(name + "\t" + coordinate(axis.normal()));
                        }
                    }
                }
            }
            try (Writer out = Files.newBufferedWriter(Path.of(args[1]))) {
                app.getExporter("vef").doExport(doc, out, 480, 640);
            }
            try (PrintWriter out = new PrintWriter(Files.newBufferedWriter(Path.of(args[2])))) {
                for (Manifestation m : doc.getDocumentModel().getRealizedModel()) {
                    if (m.isHidden()) continue;
                    if (m instanceof Connector c) {
                        out.println("V\t" + coordinate(c.getLocation()));
                    } else if (m instanceof Strut s) {
                        out.println("E\t" + coordinate(s.getLocation()) + "\t" + coordinate(s.getLocation().plus(s.getOffset())));
                    }
                }
            }
        }
    }
}
